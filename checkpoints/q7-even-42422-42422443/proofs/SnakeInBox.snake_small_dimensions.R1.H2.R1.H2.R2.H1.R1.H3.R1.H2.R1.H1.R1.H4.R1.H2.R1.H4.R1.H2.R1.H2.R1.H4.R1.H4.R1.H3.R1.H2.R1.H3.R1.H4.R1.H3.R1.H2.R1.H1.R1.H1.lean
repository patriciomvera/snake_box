import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s29321 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 2214830097) (lf 100059853537296) (lf 2214830097) (lf 2214830097)) (node (lf 59928551710733) (lf 16912449600) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679219) (lf 8560117989505461846028) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476770955) (lf 3506557) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 7379535382582227583000) (lf 12282388627) (lf 12282388627)) (node (lf 12691900407449987498056) (lf 1117010363386036310) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16980598971) (lf 11141021734) (lf 16980598971) (lf 16980598971))) (node (node (lf 86321931657363) (lf 900827138327379996) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124557991190806554) (lf 85767007764508) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843423) (lf 12348809272) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 127557442535506) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550627475) (lf 109962102440008) (lf 12550627475) (lf 12550627475)) (node (lf 47833655336967) (lf 1008906378532094006) (lf 47833655336967) (lf 47833655336967)) (node (lf 9076870068535266164902) (lf 1044912086343319560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440943) (lf 8117477227315245695044) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 13422362640) (lf 417827) (lf 417827)) (node (lf 15101190345) (lf 13422690376) (lf 15101190345) (lf 15101190345)) (node (lf 8121147507) (lf 8117450174931155845132) (lf 8121147507) (lf 8121147507))) (node (node (lf 9887797105876965343236) (lf 89620666875920) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772796967) (lf 109961363914776) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008925627905540248) (lf 105015977410568) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 68727329366109) (lf 115460666966066) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838659591) (lf 1335342) (lf 5838659591) (lf 5838659591)) (node (lf 1423205656064114716) (lf 113260167282716) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 9445746397716005191840) (lf 15570108511) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3482023) (lf 8707755006783841157158) (lf 3482023) (lf 3482023))) (node (node (lf 85837127537679366701088780) (lf 1135020366734786638) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486430125394151096454) (lf 136351656640566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 14764703752) (lf 7449976939) (lf 7449976939)) (node (lf 3277113) (lf 8707836091368343273546) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 1117015860944044048) (lf 1400875) (lf 1400875)) (node (lf 981902380672499858) (lf 1117010363385823308) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9150697582724241866934) (lf 8560280119092047478796) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 113259295359110) (lf 119857706909712) (lf 113259295359110) (lf 113259295359110)) (node (lf 135801968418967) (lf 9298122867041077215256) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956933029675210) (lf 860285394758287372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513899808129212) (lf 107764756545596) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31337759285257) (lf 1008913531129298998) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 102259682132014) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 1062957271447494724) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 8707746009480191049784) (lf 3490065) (lf 3490065))) (node (node (lf 121508719763613) (lf 123158389456992) (lf 121508719763613) (lf 121508719763613)) (node (lf 13490512069) (lf 12482871354) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930667) (lf 972885277557686280) (lf 68727060930667) (lf 68727060930667)) (lf 3522881))) (node (node (node (lf 40133852209159) (lf 3277173) (lf 40133852209159) (lf 40133852209159)) (node (lf 129754989936780) (lf 9297861658262689251352) (lf 129754989936780) (lf 129754989936780)) (node (lf 9076798002144061571270) (lf 123159664394326) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956185305) (lf 9933062164) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10134659219) (lf 89620398833688) (lf 10134659219) (lf 10134659219)) (node (lf 12416639129) (lf 1116978477548290076) (lf 12416639129) (lf 12416639129)) (node (lf 12839492374438441861196) (lf 891817739512496148) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2056383) (lf 13154287684) (lf 2056383) (lf 2056383))) (node (node (lf 828750302635278484) (lf 113260637044800) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1728707) (lf 1117005965339246638) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 1044950569250971730) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 7748542341442337062972) (lf 3440927) (lf 3440927))) (node (node (lf 516111) (lf 963853888912556048) (lf 516111) (lf 516111)) (node (lf 99740291233316286277107722) (lf 1135017065582231616) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449927759) (lf 101164465455116) (lf 7449927759) (lf 7449927759)) (lf 3195211)))) (node (node (node (node (lf 90119) (lf 3227993) (lf 90119) (lf 90119)) (node (lf 4362346521) (lf 12482723856) (lf 4362346521) (lf 4362346521)) (node (lf 59929625468941) (lf 1117015860944044096) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577880243) (lf 7305757406889440149516) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 3408255) (lf 11476885643) (lf 11476885643)) (node (lf 16308920467) (lf 9150422813661565763608) (lf 16308920467) (lf 16308920467)) (node (lf 12691900407449987383320) (lf 1117015860944175200) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16846250171) (lf 107763548586026) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537345173) (lf 10940022812) (lf 10537345173) (lf 10537345173)) (node (lf 138001260109979) (lf 85769423683612) (lf 138001260109979) (lf 138001260109979)) (node (lf 1843297) (lf 13154115652) (lf 1843297) (lf 1843297)) (node (lf 141304157634784) (lf 127557845188696) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 14698373275) (lf 1597516) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 109963377180726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 882786895388639240) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162419) (lf 8117540277710028996676) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335443) (lf 3162467) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 622608) (lf 1368103) (lf 1368103)) (node (lf 15034073288) (lf 9298276015816687157320) (lf 15034073288) (lf 15034073288)) (node (lf 7986896951) (lf 7748524300655548481548) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537246853) (lf 107214597963792) (lf 10537246853) (lf 10537246853)) (node (lf 65424767508503) (lf 963853888912982040) (lf 65424767508503) (lf 65424767508503)) (node (lf 1794139) (lf 115461539381256) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 129754318340146) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282175639) (lf 136352529055790) (lf 12282175639) (lf 12282175639)) (node (lf 16980091067) (lf 10469900316) (lf 16980091067) (lf 16980091067)) (node (lf 942187) (lf 1564788) (lf 942187) (lf 942187)) (node (lf 3260681) (lf 7969822200036403380274) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663781805736230924) (lf 15033983072) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 48933166964805) (lf 1135007169977909302) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181262891) (lf 972868784883023880) (lf 7181262891) (lf 7181262891)) (node (lf 3440955) (lf 8707908158857985982556) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1543577607) (lf 3211631) (lf 1543577607) (lf 1543577607)) (node (lf 10994736881380117200906) (lf 702645107840745496) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48934106587207) (lf 123152819290188) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440295513) (lf 93468420816916) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1224996691971784716) (lf 13087146000) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651826838) (lf 9150593950447406153752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 909832137485139980) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 118759872987196) (lf 1056879) (lf 1056879))) (node (node (lf 48932092846089) (lf 1135007172595253302) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806492703664705601592) (lf 524334) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8929278100447367282850) (lf 990900782491205702) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195157) (lf 8707773031077955321912) (lf 3195157) (lf 3195157))) (node (node (lf 6936696433977169445004) (lf 1135030264486920288) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 128107668906183) (lf 123157785346106) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727060930637) (lf 972886377069330440) (lf 68727060930637) (lf 68727060930637)) (lf 3227973))) (node (node (node (lf 9740205138888510980100) (lf 3375481) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11142112669538808283150) (lf 1008889885857529880) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9076798001593970114710) (lf 123159932829786) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531562716496056) (lf 8117450179329202356244) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12013723795) (lf 963877532842246168) (lf 12013723795) (lf 12013723795)) (node (lf 2039993) (lf 819740899189112860) (lf 2039993) (lf 2039993)) (node (lf 139103053766813) (lf 945837291984273428) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 120959567364166) (lf 1958079) (lf 1958079))) (node (node (lf 972878685320454294) (lf 119857706909760) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 97926681079912863791333380) (lf 15033172014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 1044953867785855064) (lf 7449927751) (lf 7449927751)) (node (lf 3162407) (lf 8117540273311982485564) (lf 3162407) (lf 3162407))) (node (node (lf 1319055) (lf 837755296490422288) (lf 1319055) (lf 1319055)) (node (lf 129206509461643) (lf 123151745384512) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911055) (lf 111060070252556) (lf 16040911055) (lf 16040911055)) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 6510092321) (lf 1135009369000722448) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339913230) (lf 1135043453861691456) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1126035163082014898) (lf 8117414146134136815628) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 12685041813) (lf 927825091357048856) (lf 12685041813) (lf 12685041813)) (node (lf 136903762043081) (lf 105012755791880) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727732084845) (lf 120957688315946) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237015) (lf 89620667564060) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 109961632350236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450695200) (lf 13556768842) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 129757136912476) (lf 3219847) (lf 3219847))) (node (node (lf 33537051025429) (lf 136347495530563) (lf 33537051025429) (lf 33537051025429)) (node (lf 113812943986823) (lf 963870381587398710) (lf 113812943986823) (lf 113812943986823)) (node (lf 16712016103) (lf 11945787400) (lf 16712016103) (lf 16712016103)) (node (lf 3309875) (lf 8707854102468317904964) (lf 3309875) (lf 3309875)))) (node (node (node (lf 872488965) (lf 3309923) (lf 872488965) (lf 872488965)) (node (lf 12282290311) (lf 14362001424) (lf 12282290311) (lf 12282290311)) (node (lf 12470512453668972421186) (lf 14362001484) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130791) (lf 7748542315054057996300) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 109962102112272) (lf 5301739535) (lf 5301739535)) (node (lf 65424633159703) (lf 1134990677303197720) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357895706) (lf 120959097602056) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180253) (lf 108863999754296) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12282159239) (lf 107214598045750) (lf 12282159239) (lf 12282159239)) (node (lf 1548445) (lf 1008892085954936860) (lf 1548445) (lf 1548445)) (node (lf 1990885) (lf 972882534281707562) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 8117414170323392626744) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186381) (lf 1597552) (lf 103914386186381) (lf 103914386186381)) (node (lf 48933166964745) (lf 927843783054721082) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726059) (lf 972878680487821320) (lf 15906726059) (lf 15906726059)) (lf 3309885))) (node (node (node (lf 4765048839) (lf 3441009) (lf 4765048839) (lf 4765048839)) (node (lf 1053944578863022218) (lf 7379400274593406222360) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 119311441748167) (lf 138546787516492) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077753) (lf 107762072190996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1543675923) (lf 107212584632344) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023607) (lf 9298275989428408090648) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555816989) (lf 1044940126306500620) (lf 53332555816989) (lf 53332555816989)) (node (lf 909407) (lf 12617416764) (lf 909407) (lf 909407))) (node (node (lf 84628054252196339615170568) (lf 13087752250) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1597507) (lf 109956263641134) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 1062958370959122502) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 7969876248729490063420) (lf 3424537) (lf 3424537))) (node (node (lf 8117414157133615890572) (lf 1135043456478969976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1044953874296258756) (lf 9298167921729048674362) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16980484331) (lf 1062970465587003400) (lf 16980484331) (lf 16980484331)) (lf 3162439))) (node (node (node (lf 1812045835) (lf 3506553) (lf 1812045835) (lf 1812045835)) (node (lf 1466419) (lf 7379517368183718068248) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 15033303136) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615731) (lf 103365233573926) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161436819) (lf 107212585173016) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 9150404801462079504412) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520860) (lf 1044916484390510612) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067569) (lf 115462277578826) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959660571) (lf 136352529055808) (lf 3959660571) (lf 3959660571)) (node (lf 125357748953282) (lf 1117015860944044078) (lf 125357748953282) (lf 125357748953282)) (node (lf 16577798375) (lf 666609712007053320) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 1044938475428446268) (lf 3309863) (lf 3309863))) (node (node (lf 1564827) (lf 10469212176) (lf 1564827) (lf 1564827)) (node (lf 1053955576127045770) (lf 13825065024) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323242088) (lf 127552744914956) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490127)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 123156108116120) (lf 123151745286160) (lf 123156108116120) (lf 123156108116120)) (node (lf 16040714439) (lf 1117002666804346952) (lf 16040714439) (lf 16040714439)) (node (lf 1675405039932162148) (lf 7305793435686459179020) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 15944059559941) (lf 1597475) (lf 15944059559941) (lf 15944059559941)) (node (lf 12349489300) (lf 83570400428056) (lf 12349489300) (lf 12349489300)) (node (lf 123709622395033) (lf 778248) (lf 123709622395033) (lf 123709622395033)) (node (lf 70926889558125) (lf 103366038880306) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5838675991) (lf 107214866432046) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 10469605404) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821469) (lf 14496292952) (lf 17248821469) (lf 17248821469)) (node (lf 3293443) (lf 15838642284) (lf 3293443) (lf 3293443))) (node (node (lf 51129237020685) (lf 13826023502) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211393151111) (lf 117659958689846) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638241481) (lf 13288128520) (lf 15638241481) (lf 15638241481)) (node (lf 3424567) (lf 8707836089169320017990) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3260777) (lf 4630618117) (lf 4630618117)) (node (lf 1908903) (lf 16643981328) (lf 1908903) (lf 1908903)) (node (lf 133605361377491) (lf 16643981388) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 8707809035685718540300) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301723143) (lf 1335312) (lf 5301723143) (lf 5301723143)) (node (lf 101717107957911) (lf 10201464856) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139083) (lf 129749620613128) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104127525053) (lf 120958627840056) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1253401) (lf 13087719478) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 9298275991627431346204) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 972882535221231672) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 7453367412465659838520) (lf 3375377) (lf 3375377))) (node (node (lf 103914654638229) (lf 117658683834454) (lf 103914654638229) (lf 103914654638229)) (node (lf 57729259970569) (lf 1116994970222854202) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250155) (lf 972880879511109640) (lf 16846250155) (lf 16846250155)) (lf 3408193))) (node (node (node (lf 13355901063) (lf 3539313) (lf 13355901063) (lf 13355901063)) (node (lf 1548429) (lf 8043483061248158040088) (lf 1548429) (lf 1548429)) (node (lf 119311441649815) (lf 136353267253326) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445950943320) (lf 118757188632596) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3422740499) (lf 83567178965016) (lf 3422740499) (lf 3422740499)) (node (lf 1405189058732695606) (lf 85767007617052) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 68725987057741) (lf 9932890132) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105583) (lf 118760409858116) (lf 2105583) (lf 2105583))) (node (node (lf 119307280507029) (lf 107214866874426) (lf 119307280507029) (lf 119307280507029)) (node (lf 680003) (lf 7516815406) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 1062960575552520266) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 882808888842813500) (lf 3490077) (lf 3490077))) (node (node (lf 221207) (lf 837753097467133968) (lf 221207) (lf 221207)) (node (lf 43435877294091) (lf 109956263641152) (lf 43435877294091) (lf 43435877294091)) (node (lf 7584211023) (lf 7231790286609372577804) (lf 7584211023) (lf 7584211023)) (lf 3293511))) (node (node (node (lf 2885902347) (lf 3375485) (lf 2885902347) (lf 2885902347)) (node (lf 11289920813158002606098) (lf 819738702581776408) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526963769417) (lf 16912449648) (lf 66526963769417) (lf 66526963769417)) (node (lf 8255135803) (lf 118758396592166) (lf 8255135803) (lf 8255135803))) (node (node (lf 1243008891927830546) (lf 107212853067804) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 67623924949035) (lf 8264979100320919928860) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 12819185706) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 129755928952906) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361555) (lf 13423370312) (lf 10537361555) (lf 10537361555)) (node (lf 125357547602052) (lf 102266795671606) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911015) (lf 882782497342062600) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 8560181070686570725444) (lf 3309867) (lf 3309867))) (node (node (lf 1564815) (lf 102258474074128) (lf 1564815) (lf 1564815)) (node (lf 59928551710789) (lf 14630469696) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200723048) (lf 7231952416195958210572) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3227987))))) (node (node (node (node (node (lf 90117) (lf 3539287) (lf 90117) (lf 90117)) (node (lf 4362346525) (lf 12214255632) (lf 4362346525) (lf 4362346525)) (node (lf 59929625468997) (lf 1135024762163740736) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986896947) (lf 8707691942095406694412) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624254603) (lf 3539325) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 837753098675372056) (lf 16308953267) (lf 16308953267)) (node (lf 12691792317210438467608) (lf 9298276023513268551766) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16846315739) (lf 97867943788586) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268876947) (lf 89620667269148) (lf 10268876947) (lf 10268876947)) (node (lf 103916399648923) (lf 927827290380304412) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 12819333180) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 129756465823826) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698111123) (lf 109964249923656) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768226848834) (lf 100063074844726) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1908841) (lf 1062926485121237000) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 8707773037675025088580) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 981894675969933328) (lf 1368227) (lf 1368227)) (node (lf 15034073288) (lf 136352864600136) (lf 15034073288) (lf 15034073288)) (node (lf 8121147479) (lf 8560172032700990390284) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887797112474035109892) (lf 107212852920336) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339772796951) (lf 7896107267041817853976) (lf 31339772796951) (lf 31339772796951)) (node (lf 1117015867454570648) (lf 108864469516296) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 68727329366077) (lf 118759201898546) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838921751) (lf 1597486) (lf 5838921751) (lf 5838921751)) (node (lf 1423205656265465884) (lf 9150512887853136592924) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 942181) (lf 15838576703) (lf 942181) (lf 942181)) (node (lf 3383707) (lf 8560262118987189125158) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736280084) (lf 14362894422) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466154191170060422) (lf 138550679928886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255283307) (lf 15570108424) (lf 8255283307) (lf 8255283307)) (node (lf 3326265) (lf 8707854105766852788298) (lf 3326265) (lf 3326265)))) (node (node (node (lf 107762072780933) (lf 3260781) (lf 107762072780933) (lf 107762072780933)) (node (lf 32438747488267) (lf 136347495825424) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089988771729391762) (lf 1008926169741606988) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2039929) (lf 8707854071681992327180) (lf 2039929) (lf 2039929))) (node (node (lf 9346855575561) (lf 123156241842192) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 8265123213309972791320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 846753702135431180) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139548160517701820) (lf 108864268189756) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 48929945329673) (lf 100066497790006) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564859) (lf 12482723886) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 909835982755938374) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 7969885253729721565240) (lf 3522833) (lf 3522833))) (node (node (lf 103914386137229) (lf 1117015863829921888) (lf 103914386137229) (lf 103914386137229)) (node (lf 119310502125765) (lf 102262098198586) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792478797) (lf 990899676335603720) (lf 68726792478797) (lf 68726792478797)) (lf 3547567))) (node (node (node (lf 13745036271621) (lf 3309941) (lf 13745036271621) (lf 13745036271621)) (node (lf 25841409253391) (lf 819738698689396760) (lf 25841409253391) (lf 25841409253391)) (node (lf 8191327264458147414166) (lf 14362214486) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315186392) (lf 6936804515414115024916) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10403094675) (lf 107212584878104) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 6863008536317934354460) (lf 16711622839) (lf 16711622839)) (node (lf 12839492374438441861148) (lf 891794096455729172) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023663) (lf 111063962566726) (lf 2023663) (lf 2023663))) (node (node (lf 972865490711134356) (lf 1335360) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1613893) (lf 1135020364117164078) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1062964973599031378) (lf 7449944167) (lf 7449944167)) (node (lf 3473695) (lf 7969903270327254335548) (lf 3473695) (lf 3473695))) (node (node (lf 86441664369572614215221262) (lf 1008889885857349648) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 622656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 103363488743436) (lf 7449731119) (lf 7449731119)) (lf 3244363)))) (node (node (node (node (lf 155655) (lf 3277145) (lf 155655) (lf 155655)) (node (lf 6509830169) (lf 1008908577555300368) (lf 6509830169) (lf 6509830169)) (node (lf 12249124504285601103884) (lf 1135030259721961536) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846315731) (lf 7453331359479384997900) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 3441023) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 9297996766251510611992) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709622509769) (lf 9298276029010826690656) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846119099) (lf 108863060230186) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268876933) (lf 13087506460) (lf 10268876933) (lf 10268876933)) (node (lf 7010609527555859234970) (lf 1116978477548437532) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450695256) (lf 13289119814) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3162371) (lf 129756868477016) (lf 3162371) (lf 3162371))) (node (node (lf 8043618171440365453450) (lf 123156241842252) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768159698950) (lf 7896107283534492270646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282160193960349040712) (lf 990873288056143880) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195187) (lf 8560262135479863541828) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597587) (lf 3195235) (lf 1597587) (lf 1597587)) (node (lf 30239724199943) (lf 136347495530512) (lf 30239724199943) (lf 30239724199943)) (node (lf 1835208) (lf 13825065036) (lf 1835208) (lf 1835208)) (node (lf 7986798679) (lf 8117459182130410602508) (lf 7986798679) (lf 7986798679))) (node (node (lf 85771370446980) (lf 102265520603152) (lf 85771370446980) (lf 85771370446980)) (node (lf 30239992635415) (lf 1008889885857775640) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 115455096930312) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 11946328114) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429659287) (lf 837769597188259894) (lf 14429659287) (lf 14429659287)) (node (lf 12685107357) (lf 136349911810076) (lf 12685107357) (lf 12685107357)) (node (lf 106994141370981130044981282) (lf 950367) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 7969876243231931924530) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 917539) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259987013) (lf 9298276005921082507318) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 846777889042399240) (lf 16040960235) (lf 16040960235)) (lf 3473723))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 12550758539) (lf 6715317487938654404632) (lf 12550758539) (lf 12550758539)) (node (lf 48934106587159) (lf 1117015860944044108) (lf 48934106587159) (lf 48934106587159)) (node (lf 70926621122665) (lf 97866467393556) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1224996691971784712) (lf 136350381572112) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653868811560468630) (lf 9298167903037351002136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 945860934504169484) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 120958896275516) (lf 1007735) (lf 1007735))) (node (node (lf 84626873552489231146975240) (lf 102265520652346) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 96718788228421268288241696) (lf 7516717102) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 990900776048754758) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 7305793462074738245692) (lf 3277077) (lf 3277077))) (node (node (lf 8117414157133615939732) (lf 136350381572208) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14564270277) (lf 12483166266) (lf 14564270277) (lf 14564270277)) (node (lf 13429788193594314408036) (lf 1044943972181000200) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260741))) (node (node (node (lf 9740205143286557491204) (lf 3424633) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11142328850567594852390) (lf 1116976278525034520) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1777753) (lf 14630649946) (lf 1777753) (lf 1777753)) (node (lf 9445854497302006923448) (lf 8117540251321749930004) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14161207443) (lf 1008895936929988632) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 100066027552796) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218653) (lf 972882532805312532) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445859000902036996286) (lf 127556637229126) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 972878685320454292) (lf 123156241842240) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 11953940559313576148996) (lf 917550) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798631) (lf 1062968266563772504) (lf 7986798631) (lf 7986798631)) (node (lf 3211559) (lf 8560262131081817030716) (lf 3211559) (lf 3211559))) (node (node (lf 1564833) (lf 85766202163216) (lf 1564833) (lf 1564833)) (node (lf 129207314768011) (lf 7516815424) (lf 129207314768011) (lf 129207314768011)) (node (lf 131407344877774) (lf 115458116829196) (lf 131407344877774) (lf 131407344877774)) (lf 3490125)))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1138821) (lf 1138821)) (node (lf 10805813401) (lf 109955995140112) (lf 10805813401) (lf 10805813401)) (node (lf 13893198023) (lf 13422395464) (lf 13893198023) (lf 13893198023)) (node (lf 68727597867123) (lf 8560136003903971360780) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944059559947) (lf 13086515216) (lf 15944059559947) (lf 15944059559947)) (node (lf 12685090965) (lf 10201071640) (lf 12685090965) (lf 12685090965)) (node (lf 119311441666201) (lf 105013292728328) (lf 119311441666201) (lf 119311441666201)) (node (lf 68727732084797) (lf 129753781469226) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1677910035) (lf 107212853608476) (lf 1677910035) (lf 1677910035)) (node (lf 9224227823600260169882) (lf 7896107269240841109532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450662432) (lf 14094426194) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3227907) (lf 14764900444) (lf 3227907) (lf 3227907))) (node (node (lf 33537051025421) (lf 136352529055820) (lf 33537051025421) (lf 33537051025421)) (node (lf 127008023060679) (lf 1008906378532192310) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257865) (lf 12348489736) (lf 15638257865) (lf 15638257865)) (node (lf 3326259) (lf 8707908145663846449220) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 1409359877) (lf 1409359877)) (node (lf 15503646887) (lf 14630469648) (lf 15503646887) (lf 15503646887)) (node (lf 12470404365078690807826) (lf 14630469708) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130775) (lf 7969903243938975268876) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154239499) (lf 109964249595920) (lf 3154239499) (lf 3154239499)) (node (lf 93696104730989123407855638) (lf 117657945423896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 120952655151112) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067049149) (lf 111063023042616) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429642887) (lf 900827140072210486) (lf 14429642887) (lf 14429642887)) (node (lf 2072765) (lf 9298167905236374257692) (lf 2072765) (lf 2072765)) (node (lf 1876163) (lf 990896932791222314) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 8560136028093227171896) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230797) (lf 16644595832) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259986953) (lf 12482773050) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 990893079265738760) (lf 16040943819) (lf 16040943819)) (lf 3326269))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 1548459) (lf 7600761203478323494936) (lf 1548459) (lf 1548459)) (node (lf 135804250415315) (lf 1135043453861691468) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528305946681) (lf 108861583835156) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1812111379) (lf 819744752580083736) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136281) (lf 819740897712652316) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605901) (lf 1062954524816015372) (lf 68725718605901) (lf 68725718605901)) (node (lf 115457138689183988937637950) (lf 108864805060676) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84628054252200188107210760) (lf 1008908582051905594) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 565315) (lf 13422362670) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 945866978798223434) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 8117450201319434911804) (lf 3490073) (lf 3490073))) (node (node (lf 270363) (lf 702645106632753168) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 1116994970223247418) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 1062977062656868360) (lf 16980484325) (lf 16980484325)) (lf 3211591))) (node (node (node (lf 2885787659) (lf 3539321) (lf 2885787659) (lf 2885787659)) (node (lf 32439284424723) (lf 819738700165857304) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526426882121) (lf 136354475212896) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615707) (lf 107763280150566) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 1116982327987077144) (lf 1220629) (lf 1220629)) (node (lf 33539064422427) (lf 9297978754052024352796) (lf 33539064422427) (lf 33539064422427)) (node (lf 1135030266232520860) (lf 1062954525352886292) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067553) (lf 118760812511306) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107144219) (lf 138549404860480) (lf 6107144219) (lf 6107144219)) (node (lf 109964384813188) (lf 1135043453861691438) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638257863) (lf 9395339272) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 7453376426261984362564) (lf 3326247) (lf 3326247))) (node (node (lf 1826971) (lf 1008892084880637968) (lf 1826971) (lf 1826971)) (node (lf 1053962173196812426) (lf 113257214492736) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242088) (lf 129751768203276) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539279)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 136347495432208) (lf 1335331) (lf 1335331)) (node (lf 13893165199) (lf 117661166649416) (lf 13893165199) (lf 13893165199)) (node (lf 1675407238955417700) (lf 7453367388276404027404) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 42332338626565) (lf 138549404860483) (lf 42332338626565) (lf 42332338626565)) (node (lf 12617924756) (lf 1116976278525181976) (lf 12617924756) (lf 12617924756)) (node (lf 136904298930329) (lf 91265840758792) (lf 136904298930329) (lf 136904298930329)) (node (lf 70926889558109) (lf 107764085456946) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 3691175955) (lf 109964249595950) (lf 3691175955) (lf 3691175955)) (node (lf 68723570860061) (lf 963856087936237596) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101304993) (lf 14765514844) (lf 15101304993) (lf 15101304993)) (node (lf 3318163) (lf 7305793449980110340134) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569877) (lf 113260637323342) (lf 51131384569877) (lf 51131384569877)) (node (lf 127007486173319) (lf 119858981978166) (lf 127007486173319) (lf 127007486173319)) (node (lf 16712016073) (lf 13556596744) (lf 16712016073) (lf 16712016073)) (node (lf 3473719) (lf 8707908146763358076998) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 15637880999) (lf 16912449552) (lf 15637880999) (lf 15637880999)) (node (lf 120410953375891) (lf 16912449612) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781975) (lf 8117540246923703418892) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301985295) (lf 1597456) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 136349643374616) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 860268902083624972) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606910172) (lf 127555697705016) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 13745439023113) (lf 963877534855512118) (lf 13745439023113) (lf 13745439023113)) (node (lf 532543) (lf 12214255662) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 882808887433527356) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 7969876246530466807864) (lf 3408145) (lf 3408145))) (node (node (lf 121506840682645) (lf 1117010366271782998) (lf 121506840682645) (lf 121506840682645)) (node (lf 57730333745161) (lf 1135009369000771642) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772246187) (lf 990895278289027080) (lf 15772246187) (lf 15772246187)) (lf 3440961))) (node (node (node (lf 13356032135) (lf 3178869) (lf 13356032135) (lf 13356032135)) (node (lf 1941693) (lf 8264843990133075312664) (lf 1941693) (lf 1941693)) (node (lf 135804116164807) (lf 138552290541646) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 120956211920916) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3422773267) (lf 89620398735384) (lf 3422773267) (lf 3422773267)) (node (lf 1515703) (lf 927827290380156956) (lf 1515703) (lf 1515703)) (node (lf 53332555702301) (lf 860280997248581652) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105535) (lf 120959433146436) (lf 2105535) (lf 2105535))) (node (node (lf 101715631349909) (lf 1135009371618508858) (lf 101715631349909) (lf 101715631349909)) (node (lf 1614019) (lf 136347495530542) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 972892974609006674) (lf 15638241477) (lf 15638241477)) (node (lf 3522845) (lf 7453376421863937851452) (lf 3522845) (lf 3522845))) (node (node (lf 221199) (lf 83567178874896) (lf 221199) (lf 221199)) (node (lf 99740291233317385855918146) (lf 13422362688) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584210991) (lf 7969660049559096819724) (lf 7584210991) (lf 7584210991)) (lf 3342663))) (node (node (node (lf 5033517067) (lf 3391869) (lf 5033517067) (lf 5033517067)) (node (lf 11289920815357025861650) (lf 9150404799263056248856) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332287234073) (lf 138555109113976) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980599027) (lf 120957419880486) (lf 16980599027) (lf 16980599027))) (node (node (lf 1243006692703223812) (lf 878301993364799516) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 94902964506261946789871642) (lf 837755300114546716) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778331) (lf 11409285162) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 13556940874) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361547) (lf 963880284506996808) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 900819985864589366) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 891789696731021320) (lf 16577781959) (lf 16577781959)) (node (lf 3326251) (lf 8707755023276515573828) (lf 3326251) (lf 3326251))) (node (node (lf 8191210140627507527822) (lf 4295344144) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 42336231399437) (lf 15033172032) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200706664) (lf 7453313345080875483148) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3277139))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 155653) (lf 155653)) (node (lf 6509830173) (lf 1116992771199516688) (lf 6509830173) (lf 6509830173)) (node (lf 51132458639373) (lf 1135026961187029056) (lf 51132458639373) (lf 51132458639373)) (node (lf 7718199347) (lf 828739305035202572) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 3359103) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 102264782405656) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987498008) (lf 9298167939321234718810) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16846315707) (lf 101166478721066) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312403) (lf 107212853313564) (lf 10537312403) (lf 10537312403)) (node (lf 102816351084699) (lf 10469507100) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 12617244732) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 14093811794) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550627467) (lf 622627) (lf 12550627467) (lf 12550627467)) (node (lf 98530627489893313900199942) (lf 1135007169977516086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642343) (lf 9932275720) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506479) (lf 7969939303522319876164) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 1117002666804314128) (lf 1400995) (lf 1400995)) (node (lf 1687752) (lf 138551887888456) (lf 1687752) (lf 1687752)) (node (lf 8121147447) (lf 8707745985290935238668) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887797112474236461060) (lf 13086605328) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 31339772698647) (lf 9150485864056349065240) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117012018962432152) (lf 108858027065352) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 68727329235005) (lf 120958225186866) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10268893331) (lf 117660831105070) (lf 10268893331) (lf 10268893331)) (node (lf 1548475) (lf 119857237147676) (lf 1548475) (lf 1548475)) (node (lf 876647) (lf 15839256684) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 8117414162626811232298) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280076) (lf 14631329882) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466157489704943750) (lf 9150593966940080570422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 15838576648) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 1062960570519355466) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3309933) (lf 1105927) (lf 1105927)) (node (lf 58827831894059) (lf 138546787516432) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089990970752647314) (lf 119854284357708) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440393833) (lf 8707908114877520871436) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 18143082815497) (lf 123158389325840) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651925158) (lf 9298140881439586730008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 891817738975625228) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060608667254972) (lf 111063291478076) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 48932092846101) (lf 107214598438966) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564855) (lf 1116994970222805038) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 945864779774967878) (lf 1990851) (lf 1990851)) (node (lf 3391763) (lf 8560181064089500958776) (lf 3391763) (lf 3391763))) (node (node (lf 121506572181645) (lf 1117015865977405536) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564270279) (lf 1116994970222952506) (lf 14564270279) (lf 14564270279)) (node (lf 68727060930661) (lf 1044942872669356040) (lf 68727060930661) (lf 68727060930661)) (lf 3178821))) (node (node (node (lf 40133852209157) (lf 3342709) (lf 40133852209157) (lf 40133852209157)) (node (lf 61026049810471) (lf 83567179055128) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798002144061571222) (lf 136353804124246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315186360) (lf 8117396136133673811988) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12013707411) (lf 13087473688) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297241) (lf 819740898383806492) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103322218715) (lf 909808494965243924) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023615) (lf 115462009143366) (lf 2023615) (lf 2023615))) (node (node (lf 7969822190145161576596) (lf 1597504) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11953940561512800755778) (lf 14362001454) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047274567) (lf 1062964968028889170) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 8707773033276978577468) (lf 3490079) (lf 3490079))) (node (node (lf 1319067) (lf 1116976278524854288) (lf 1319067) (lf 1319067)) (node (lf 129207314800843) (lf 117653516156992) (lf 129207314800843) (lf 129207314800843)) (node (lf 110620845065368920025317422) (lf 107761535320076) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3260747)))) (node (node (node (node (lf 548883) (lf 3342681) (lf 548883) (lf 548883)) (node (lf 4362346513) (lf 102262098051088) (lf 4362346513) (lf 4362346513)) (node (lf 1695823) (lf 136347495825472) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 7748479264659274694668) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 3473791) (lf 13624500363) (lf 13624500363)) (node (lf 12685090995) (lf 900803493190172696) (lf 12685090995) (lf 12685090995)) (node (lf 136904298930391) (lf 1135043453861691504) (lf 136904298930391) (lf 136904298930391)) (node (lf 9298289549712696230074) (lf 111062083518506) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537312389) (lf 963877533110681628) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150620029098) (lf 1134992876326354972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12986944728738600517664) (lf 13288333382) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3187075) (lf 14496464984) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 10939662412) (lf 1286173) (lf 1286173)) (node (lf 118211393167559) (lf 9150485880549023481910) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196222757368004680) (lf 11140382728) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3227955) (lf 8707836088069808390212) (lf 3227955) (lf 3227955)))) (node (node (node (lf 7158066364012550996100) (lf 3228003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 138546787221520) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728595) (lf 981897974504865868) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 8560181039900245147660) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 107214866432016) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 83570400526360) (lf 65424633258023) (lf 65424633258023)) (node (lf 104575551798932480008470554) (lf 118760074313736) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658288700) (lf 103366441533496) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159251) (lf 878304194132918326) (lf 12282159251) (lf 12282159251)) (node (lf 16980091067) (lf 138548935098396) (lf 16980091067) (lf 16980091067)) (node (lf 1892581) (lf 846770194809847850) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 7231970454783723536440) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186389) (lf 1335408) (lf 103914386186389) (lf 103914386186389)) (node (lf 40136939708425) (lf 900822184887844922) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 882806686598234120) (lf 16846266603) (lf 16846266603)) (lf 3506491))) (node (node (node (lf 4764803079) (lf 3375473) (lf 4764803079) (lf 4764803079)) (node (lf 15772115115) (lf 6862891440528599253016) (lf 15772115115) (lf 15772115115)) (node (lf 47834326425623) (lf 1135030259721961548) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926621122649) (lf 101165002326036) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1224996691971768328) (lf 138549404860432) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1515577) (lf 1116976278525575192) (lf 1515577) (lf 1515577)) (node (lf 53332555817037) (lf 972882532268441612) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007727) (lf 127555966140476) (lf 1007727) (lf 1007727))) (node (node (lf 84628054144109948558278664) (lf 900827140340645946) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11806492703664705601568) (lf 136347495432238) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315726437) (lf 1044943972181205062) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 7453367414664683094076) (lf 3293461) (lf 3293461))) (node (node (lf 8117414157133615939724) (lf 136352529055856) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15638012101) (lf 136351925076026) (lf 15638012101) (lf 15638012101)) (node (lf 13429734148749317144652) (lf 1062958370958917640) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3293509))) (node (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852366) (lf 1134990677302951960) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332287348809) (lf 136354072559706) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153058409375531192) (lf 8560280123490093989908) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12013756563) (lf 1008913529116033048) (lf 12013756563) (lf 12013756563)) (node (lf 16711622809) (lf 8264961085922410414108) (lf 16711622809) (lf 16711622809)) (node (lf 138553499295962) (lf 972858889748545556) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105473) (lf 129755660517446) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 10939662400) (lf 1269787) (lf 1269787)) (node (lf 11953940561512599404548) (lf 16643981358) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6912794663) (lf 1044956066809110620) (lf 6912794663) (lf 6912794663)) (node (lf 3227943) (lf 972880881390387260) (lf 3227943) (lf 3227943))) (node (node (lf 1269911) (lf 900805692213133328) (lf 1269911) (lf 1269911)) (node (lf 1053962173398212802) (lf 136347495530560) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856946281) (lf 118756651761676) (lf 62129856946281) (lf 62129856946281)) (lf 3359055)))) (node (node (node (node (lf 1204357) (lf 3244381) (lf 1204357) (lf 1204357)) (node (lf 15100813469) (lf 5100797968) (lf 15100813469) (lf 15100813469)) (node (lf 16040714443) (lf 1008916274136842312) (lf 16040714443) (lf 16040714443)) (node (lf 13724936103172250681444) (lf 8707709956493916209164) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 42332338626571) (lf 107212852977692) (lf 42332338626571) (lf 42332338626571)) (node (lf 103366442500244) (lf 981868287690801176) (lf 103366442500244) (lf 103366442500244)) (node (lf 136903762043033) (lf 81370235961352) (lf 136903762043033) (lf 136903762043033)) (node (lf 68727732019293) (lf 11409457194) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1677910023) (lf 1134996726765027356) (lf 1677910023) (lf 1677910023)) (node (lf 1548349) (lf 9150485866255372320796) (lf 1548349) (lf 1548349)) (node (lf 15101305049) (lf 14093639762) (lf 15101305049) (lf 15101305049)) (node (lf 3260675) (lf 129757942218856) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 138546787221539) (lf 18143888187405) (lf 18143888187405)) (node (lf 118210990497927) (lf 1116992771199696950) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835899593) (lf 12616957960) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359031) (lf 8707773038774536716358) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 15033171984) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470512451469747699730) (lf 15033172044) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130743) (lf 8117477196528920117260) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301723147) (lf 10939367440) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407757334) (lf 119856968712216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 127550328922120) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224653533) (lf 115461069619256) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429905047) (lf 107214598144054) (lf 14429905047) (lf 14429905047)) (node (lf 16980091037) (lf 1116978477548830748) (lf 16980091037) (lf 16980091037)) (node (lf 1876131) (lf 1062954526829281322) (lf 1876131) (lf 1876131)) (node (lf 3260685) (lf 846777892800528440) (lf 3260685) (lf 3260685))) (node (node (lf 121508719730843) (lf 16913031292) (lf 121508719730843) (lf 121508719730843)) (node (lf 57730333745221) (lf 1008908577555349562) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 882808885621522440) (lf 16040943787) (lf 16040943787)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 1400973) (lf 85772107743256) (lf 1400973) (lf 1400973)) (node (lf 119311441748119) (lf 119860592590926) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926621024313) (lf 111060607123476) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 3422724115) (lf 878301993096364056) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 837755296490569756) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398229021) (lf 105012756643852) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105595) (lf 111063828348996) (lf 2105595) (lf 2105595))) (node (node (lf 84628054252200188107194376) (lf 1008913531397734458) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 581699) (lf 622638) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 972888576562495562) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 8560172059089269456956) (lf 3375389) (lf 3375389))) (node (node (lf 270359) (lf 83565970915344) (lf 270359) (lf 270359)) (node (lf 50033081294923) (lf 1135009369001164858) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554371817700) (lf 81373255860236) (lf 138554371817700) (lf 138554371817700)) (lf 3227975))) (node (node (node (lf 5033271307) (lf 3187075) (lf 5033271307) (lf 5033271307)) (node (lf 63225878470707) (lf 100065759117336) (lf 63225878470707) (lf 63225878470707)) (node (lf 48934106505241) (lf 138553498501216) (lf 48934106505241) (lf 48934106505241)) (node (lf 8389615675) (lf 108862791794726) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944596496403) (lf 1116999920173121560) (lf 15944596496403) (lf 15944596496403)) (node (lf 67624059232283) (lf 7379535384781250838556) (lf 67624059232283) (lf 67624059232283)) (node (lf 138553297944732) (lf 1062930883168428052) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067521) (lf 120959835799626) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959644179) (lf 109962102145096) (lf 3959644179) (lf 3959644179)) (node (lf 1026930679425286276) (lf 837769590544482358) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 828739301008310280) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 7969885260326791331908) (lf 3162411) (lf 3162411))) (node (node (lf 1237135) (lf 1116978477548142608) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 1135020364117164096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662171752) (lf 9396191244) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3162451)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 138546787123216) (lf 319523) (lf 319523)) (node (lf 16040714383) (lf 119860189937736) (lf 16040714383) (lf 16040714383)) (node (lf 1675407239156768868) (lf 7748515293456293724172) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 42333143965709) (lf 89620398407696) (lf 42333143965709) (lf 42333143965709)) (node (lf 12617973908) (lf 1134990677303099416) (lf 12617973908) (lf 12617973908)) (node (lf 136903761928345) (lf 105014769303560) (lf 136903761928345) (lf 136903761928345)) (node (lf 70926889558077) (lf 108863597101106) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 5838659603) (lf 13086851118) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311901) (lf 85769423781916) (lf 68723839311901) (lf 68723839311901)) (node (lf 17248821465) (lf 14764728412) (lf 17248821465) (lf 17248821465)) (node (lf 3326211) (lf 7969885243834116915238) (lf 3326211) (lf 3326211))) (node (node (lf 51131384569869) (lf 113262784806990) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489772093634) (lf 123157516910646) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117020816129425608) (lf 14093533192) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506487) (lf 8707809069770579001418) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 10000375941) (lf 10000375941)) (node (lf 1908921) (lf 1008923970718318608) (lf 1908921) (lf 1908921)) (node (lf 133605361344659) (lf 1008923970718318668) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781943) (lf 8560262104693537964044) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 117658683621392) (lf 13892706443) (lf 13892706443)) (node (lf 100617327796375) (lf 138548666662936) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 12818939916) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606910140) (lf 129754720993336) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 31337759301641) (lf 981891933365026870) (lf 31337759301641) (lf 31337759301641)) (node (lf 516155) (lf 1116992771199516718) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 1044940129527726140) (lf 1892515) (lf 1892515)) (node (lf 3440913) (lf 8117450199120411656248) (lf 3440913) (lf 3440913))) (node (node (lf 103914654638221) (lf 1117012567442522202) (lf 103914654638221) (lf 103914654638221)) (node (lf 12101532526851584983048) (lf 109963645616186) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 9224444023324234301610) (lf 1044938474622779400) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473729))) (node (node (node (lf 891803995751956615) (lf 3195253) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1941645) (lf 702645112269930520) (lf 1941645) (lf 1941645)) (node (lf 118211661586583) (lf 1117005965339525198) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445145505848) (lf 127553281785876) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5570453523) (lf 83567380529176) (lf 5570453523) (lf 5570453523)) (node (lf 12416639129) (lf 10469359644) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057693) (lf 860285395295158292) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 127556503011396) (lf 2056439) (lf 2056439))) (node (node (lf 119307817394325) (lf 10939367488) (lf 119307817394325) (lf 119307817394325)) (node (lf 1630403) (lf 138546787221550) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 990907379560972370) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 7969885255928744820796) (lf 3359007) (lf 3359007))) (node (node (lf 778267) (lf 83567984181264) (lf 778267) (lf 778267)) (node (lf 99739700883462732043010058) (lf 109958679560256) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960527) (lf 91268860657676) (lf 7449960527) (lf 7449960527)) (lf 3424585))) (node (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 92487031319406406267060242) (lf 9297978751853001097240) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 66526963769369) (lf 1008923971792142422) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599019) (lf 127554489745446) (lf 16980599019) (lf 16980599019))) (node (node (lf 1243008891726479364) (lf 878304192388087836) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 94905178124558541550665754) (lf 9150422815860589019164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 12819251250) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 118761349382226) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550643867) (lf 981894683016511560) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 100060658925622) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 972854491231649800) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 7748542345840383574084) (lf 3359023) (lf 3359023))) (node (node (lf 1318945) (lf 376848) (lf 1318945) (lf 1318945)) (node (lf 59929625469003) (lf 917568) (lf 59929625469003) (lf 59929625469003)) (node (lf 1990771) (lf 7969822179145682452492) (lf 1990771) (lf 1990771)) (lf 3293523))))) (node (node (node (node (node (lf 548869) (lf 3211609) (lf 548869) (lf 548869)) (node (lf 2214797329) (lf 102258876825616) (lf 2214797329) (lf 2214797329)) (node (lf 59928551661581) (lf 123152819290176) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880275) (lf 7231970430594467725324) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 16308986035) (lf 837753101091291160) (lf 16308986035) (lf 16308986035)) (node (lf 12691900403601495359512) (lf 9298276025712291807322) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16846250203) (lf 103365502009386) (lf 16846250203) (lf 16846250203))) (node (node (lf 86321931657349) (lf 927831143905607708) (lf 86321931657349) (lf 86321931657349)) (node (lf 138001260109995) (lf 1008892084880932892) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 13154902084) (lf 1827023) (lf 1827023)) (node (lf 17249018081) (lf 120960775323736) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698111115) (lf 1335372) (lf 14698111115) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 900819986133090358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 846758097832804360) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522863) (lf 8707809066472044118084) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597579) (lf 3539297) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 1135017065582231568) (lf 1466531) (lf 1466531)) (node (lf 1835214) (lf 8265105225299742343240) (lf 1835214) (lf 1835214)) (node (lf 7986896983) (lf 7453376395475658784780) (lf 7986896983) (lf 7986896983))) (node (node (lf 10537246859) (lf 100066497314832) (lf 10537246859) (lf 10537246859)) (node (lf 65424767508519) (lf 10201169944) (lf 65424767508519) (lf 65424767508519)) (node (lf 1117015867454455960) (lf 111057050353672) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 68726792364093) (lf 127555295051826) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268893319) (lf 123158389325870) (lf 10268893319) (lf 10268893319)) (node (lf 12685107357) (lf 123155772080156) (lf 12685107357) (lf 12685107357)) (node (lf 942183) (lf 15838576735) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 7969876238833885413418) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663780156267462668) (lf 15033172003) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1646665) (lf 1116992771199991862) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 950280) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 8707854113463434182744) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006706695) (lf 3342701) (lf 1006706695) (lf 1006706695)) (node (lf 10994736874783047434250) (lf 1135043453861691408) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1761367) (lf 1135026961187029068) (lf 1761367) (lf 1761367)) (node (lf 66528440393817) (lf 91269397528596) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1224988445433233416) (lf 10939662352) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651925142) (lf 1008889886931681304) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 909804095509356556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 115461338054716) (lf 1056891) (lf 1056891))) (node (node (lf 31338296188937) (lf 1116999922186387510) (lf 31338296188937) (lf 31338296188937)) (node (lf 11806208975238779568160) (lf 5100797998) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990819) (lf 972886377539240006) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 8117477220718175928376) (lf 3178773) (lf 3178773))) (node (node (lf 121508719730837) (lf 1135030262339436640) (lf 121508719730837) (lf 121508719730837)) (node (lf 15638012103) (lf 9150512904345811009594) (lf 15638012103) (lf 15638012103)) (node (lf 62129722662989) (lf 1062957271447273480) (lf 62129722662989) (lf 62129722662989)) (lf 3195205))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026049777679) (lf 10200924184) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061472918) (lf 138552827412566) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315055288) (lf 7969840197942238478356) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14161191059) (lf 963859940656201752) (lf 14161191059) (lf 14161191059)) (node (lf 1515673) (lf 7379517370382741323804) (lf 1515673) (lf 1515673)) (node (lf 123709890977949) (lf 945860935041040404) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958111) (lf 118760544075846) (lf 1958111) (lf 1958111))) (node (node (lf 972878684850667668) (lf 117658683621440) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11953832472922519257092) (lf 14630469678) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047274535) (lf 990910671653404760) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 909830486607085628) (lf 3522847) (lf 3522847))) (node (node (lf 1319063) (lf 819740897712504848) (lf 1319063) (lf 1319063)) (node (lf 120410416439435) (lf 119852807848000) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 108861046964236) (lf 16040943823) (lf 16040943823)) (lf 3293515)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 1116994970222805008) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339945998) (lf 138546787516480) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16309182643) (lf 7969840193544191967244) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416606357) (lf 83567984508952) (lf 12416606357) (lf 12416606357)) (node (lf 123709622509721) (lf 1564767) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072701) (lf 118758665027626) (lf 2072701) (lf 2072701))) (node (node (lf 702645114753925252) (lf 1008913529384468508) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224227824150620029082) (lf 900805692481929244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095537184) (lf 13557555274) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3195139) (lf 127558113624156) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 136350381572172) (lf 15944730714125) (lf 15944730714125)) (node (lf 127007486189767) (lf 12214435894) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835915977) (lf 11408850952) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277107) (lf 8560280149878373056580) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1089541) (lf 3260771) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 13825064976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 63227757748243) (lf 1117005965339246668) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130803) (lf 8707754992490189996044) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154255887) (lf 10939269136) (lf 3154255887) (lf 3154255887)) (node (lf 65424633258007) (lf 1116976278525280280) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357961242) (lf 118753631862792) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672121417788) (lf 107764488110136) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642899) (lf 100066497396790) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021021) (lf 9150548916650155622428) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 945860936517435434) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 7969840217733447778360) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230805) (lf 917571) (lf 121506572230805) (lf 121506572230805)) (node (lf 57730333745223) (lf 102259682181178) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726091) (lf 891813885987192840) (lf 15906726091) (lf 15906726091)) (lf 3277117))) (node (node (node (lf 2617368583) (lf 3408241) (lf 2617368583) (lf 2617368583)) (node (lf 15771984011) (lf 702645109048705048) (lf 15771984011) (lf 15771984011)) (node (lf 103367511432038939215052822) (lf 136347495825484) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077785) (lf 103364025614356) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1204243) (lf 878287699444989976) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 1134990677303492632) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057755) (lf 990896930777956364) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 129754989428796) (lf 974959) (lf 974959))) (node (node (lf 84628054252200188107210772) (lf 927843788759089210) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11806492703664705568800) (lf 138546787123246) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852597349) (lf 1062958376529264710) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 7748515319844572790844) (lf 3326229) (lf 3326229))) (node (node (lf 8117414155484147122316) (lf 138549404860528) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15638143177) (lf 138550948364346) (lf 15638143177) (lf 15638143177)) (node (lf 13429788191944845590604) (lf 1044953867785797640) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3342661))) (node (node (node (lf 1006739467) (lf 3473785) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 819738699360550936) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526963769431) (lf 138553095848026) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 101166210285606) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 89620399128600) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 819740901605031964) (lf 1531963) (lf 1531963)) (node (lf 123160135155868) (lf 1044940126843371540) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067577) (lf 13288505414) (lf 8658067577) (lf 8658067577))) (node (node (lf 1946378259) (lf 136350381572160) (lf 1946378259) (lf 1946378259)) (node (lf 125907571875973) (lf 16912449582) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040927463) (lf 1062977062656868447) (lf 16040927463) (lf 16040927463)) (node (lf 3260711) (lf 8560280145480326545468) (lf 3260711) (lf 3260711))) (node (node (lf 1269903) (lf 85767007469584) (lf 1269903) (lf 1269903)) (node (lf 981897982089117834) (lf 138546787221568) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 70926084186217) (lf 120955675049996) (lf 70926084186217) (lf 70926084186217)) (lf 3408207)))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 1335429) (lf 1335429)) (node (lf 15100813465) (lf 524304) (lf 15100813465) (lf 15100813465)) (node (lf 13893197967) (lf 109958679593032) (lf 13893197967) (lf 13893197967)) (node (lf 1675407239156768882) (lf 846753703544717324) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 42333143932939) (lf 113260637044803) (lf 42333143932939) (lf 42333143932939)) (node (lf 12617973938) (lf 1008889885857677336) (lf 12617973938) (lf 12617973938)) (node (lf 136904298930377) (lf 1564680) (lf 136904298930377) (lf 136904298930377)) (node (lf 68727732019261) (lf 101167015591986) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3691192343) (lf 107214597963822) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 9298059818845317169180) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345474265) (lf 14497079384) (lf 141302345474265) (lf 141302345474265)) (node (lf 3285391) (lf 15570206824) (lf 3285391) (lf 3285391))) (node (node (lf 33537050976269) (lf 138549404860492) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023109831) (lf 1135007169977614390) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016101) (lf 13153894408) (lf 16712016101) (lf 16712016101)) (node (lf 3408183) (lf 8560262136579375169606) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 1409392645) (lf 1409392645)) (node (lf 1515687) (lf 917520) (lf 1515687) (lf 1515687)) (node (lf 12470512453668770955282) (lf 917580) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880279) (lf 8707773006888699510796) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154239495) (lf 113260637044752) (lf 3154239495) (lf 3154239495)) (node (lf 101717107957927) (lf 123155503644696) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 129755190755336) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224522429) (lf 118759604551736) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 7896026202252887867526) (lf 927841589735833654) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091037) (lf 1134992876326748188) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 860290895269298232) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 7305793459875714990136) (lf 3326221) (lf 3326221))) (node (node (lf 88521223348365) (lf 1008923975214694486) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166948361) (lf 102262098100282) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846250187) (lf 891816085010481160) (lf 16846250187) (lf 16846250187)) (lf 3375425))) (node (node (node (lf 11208417415) (lf 3506545) (lf 11208417415) (lf 11208417415)) (node (lf 1941675) (lf 7895909108658213191704) (lf 1941675) (lf 1941675)) (node (lf 135804250415303) (lf 13825343566) (lf 135804250415303) (lf 135804250415303)) (node (lf 66527500640313) (lf 115458653700116) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5570207763) (lf 837759151089598488) (lf 5570207763) (lf 5570207763)) (node (lf 1405158271937331224) (lf 85766202310684) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 68725718605853) (lf 12819005460) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 115461874925636) (lf 2105591) (lf 2105591))) (node (node (lf 101715094462613) (lf 102265521045562) (lf 101715094462613) (lf 101715094462613)) (node (lf 614467) (lf 123151745384494) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1044946171204460618) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 8707746011679214305340) (lf 3391773) (lf 3391773))) (node (node (lf 270351) (lf 819738698689216528) (lf 270351) (lf 270351)) (node (lf 58829174317131) (lf 9298276008120105762874) (lf 58829174317131) (lf 58829174317131)) (node (lf 1957999) (lf 6789068428839538032652) (lf 1957999) (lf 1957999)) (lf 3260743))) (node (node (node (lf 2885804043) (lf 3219847) (lf 2885804043) (lf 2885804043)) (node (lf 11289920815357227327522) (lf 8264961083723387158552) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 66526426882073) (lf 16643981424) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255332411) (lf 111061815083046) (lf 8255332411) (lf 8255332411))) (node (node (lf 10182728842672787832836) (lf 1134996726496591896) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 32439015923739) (lf 102265050841116) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553499295900) (lf 12819152934) (lf 138553499295900) (lf 138553499295900)) (node (lf 8658034801) (lf 127556905664586) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107389979) (lf 13422362659) (lf 6107389979) (lf 6107389979)) (node (lf 1026930679425286276) (lf 7379535399074901999670) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 846753699786227720) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 8117459212916736180292) (lf 3244331) (lf 3244331))) (node (node (lf 1564823) (lf 1134992876326060048) (lf 1564823) (lf 1564823)) (node (lf 51132458688581) (lf 14362001472) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723052) (lf 6936804511016068513804) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3195219)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 352291) (lf 109956263641104) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 123158724870216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 7969876222341210996748) (lf 2023543) (lf 2023543))) (node (node (lf 9887580933094851559428) (lf 107212584452112) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1499191) (lf 900803493458673688) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570696) (lf 101161445556232) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 70926889492541) (lf 111062620389426) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 3691175943) (lf 113262784528430) (lf 3691175943) (lf 3691175943)) (node (lf 1423205656265465914) (lf 1116978477548535836) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15101272225) (lf 15570821224) (lf 15101272225) (lf 15101272225)) (node (lf 3350935) (lf 8117459196424061763622) (lf 3350935) (lf 3350935))) (node (node (lf 85835946946058649289785356) (lf 1117005970372755534) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7896134315035445444742) (lf 12214730806) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 14496235528) (lf 1925227) (lf 1925227)) (node (lf 3522871) (lf 8117540281008563880010) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3178861) (lf 13221601413) (lf 13221601413)) (node (lf 15570763942) (lf 1117010363385823248) (lf 15570763942) (lf 15570763942)) (node (lf 1089990970954113218) (lf 117655261069388) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 8707836057283482812428) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 117660831105040) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418983) (lf 963853890657894424) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 9396019212) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606779068) (lf 12348981304) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 18143619751945) (lf 1008906383028650038) (lf 18143619751945) (lf 18143619751945)) (node (lf 516151) (lf 102258876825646) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 1044942872669577284) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 8560172056890246201400) (lf 3457297) (lf 3457297))) (node (node (lf 121506840682637) (lf 123156241973344) (lf 121506840682637) (lf 121506840682637)) (node (lf 12101532535098123517960) (lf 9298059835337991585850) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1941613) (lf 891820483057057800) (lf 1941613) (lf 1941613)) (lf 3506497))) (node (node (node (lf 13745036271623) (lf 3228021) (lf 13745036271623) (lf 13745036271623)) (node (lf 15906349197) (lf 9150287705672744402968) (lf 15906349197) (lf 15906349197)) (node (lf 135804116066455) (lf 9298276019115222040654) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775456473) (lf 129752305074196) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 82814444134824463330082835) (lf 107212584779800) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16711622839) (lf 1008892084880785436) (lf 16711622839) (lf 16711622839)) (node (lf 68725718491165) (lf 860288693830090772) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056431) (lf 129755526299716) (lf 2056431) (lf 2056431))) (node (node (lf 119309428007061) (lf 13086851136) (lf 119309428007061) (lf 119309428007061)) (node (lf 1663171) (lf 13825065006) (lf 1663171) (lf 1663171)) (node (lf 129757943210180) (lf 990907373118521426) (lf 129757943210180) (lf 129757943210180)) (node (lf 3408159) (lf 8560181066288524214332) (lf 3408159) (lf 3408159))) (node (node (lf 188431) (lf 10200743952) (lf 188431) (lf 188431)) (node (lf 99740291179273090748661770) (lf 1117002666804314176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960495) (lf 97865930522636) (lf 7449960495) (lf 7449960495)) (lf 3162443))) (node (node (node (lf 10403029131) (lf 3441021) (lf 10403029131) (lf 10403029131)) (node (lf 12550856883) (lf 837753097870065688) (lf 12550856883) (lf 12550856883)) (node (lf 66526426767385) (lf 9298167937122211463254) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980599003) (lf 129753513033766) (lf 16980599003) (lf 16980599003))) (node (node (lf 1243008891927830532) (lf 89620667170844) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 94905178124558541550600218) (lf 900805692213428252) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 12819300408) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 120960372670546) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698127515) (lf 1008916280780783688) (lf 14698127515) (lf 14698127515)) (node (lf 56630687899719) (lf 12214337590) (lf 56630687899719) (lf 56630687899719)) (node (lf 15503777959) (lf 990868890009567240) (lf 15503777959) (lf 15503777959)) (node (lf 3408175) (lf 7969903274725300846660) (lf 3408175) (lf 3408175))) (node (node (lf 2214830105) (lf 136347495284752) (lf 2214830105) (lf 2214830105)) (node (lf 51132458688525) (lf 16643981376) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679251) (lf 8117396131735627300876) (lf 7852679251) (lf 7852679251)) (lf 3342675))))))
set_option maxRecDepth 524288 in
private def p29321 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35413c905901f9430e0a7881f0ea321b43a8475f8ebe078a860c03b06d542fe07e877706d51e664368798a17b014c0fd46c58d8a09e285dd0b50c3142e630c90b786d642d63e68862a167035484950b18e9a218a2bac57d0aea1992857c217093205a2856c1871fe542ae02d83d0a153016c2bf83a4a14f089c340867b05150dae1a9836aa14b0d1431a8129058d428e27c87010a1d3ede0c28fb6a14319fc27486be88870d84221509f84060c5c84ec17103451d6e3e1875aa11b0844846509b8d020c3284cd0310341144e27c8512a12f0d1409482c29b17207c435c86d10d5361e6c38d719b16066c0ce8d709b17362c0cb8d7e9b0f361c6bb81991b75425636b86dd0d75424e1a9803b01f61ddc1b544438c1e110a848c17b014e0722221c0f10885423e1e884130749423627c87010a1e40841a6508b86be16ec2a450898a02126410b87050a410c3e1a1830ea10f07940f68160a10b126410b85208ef71ed43bd508381ce1112840c57d0af21baa13cc22104f141fe1098160a0fb2cac5e6831717fd41ee1b080e7088541e6340830ea0ef0d8422150758aca01342c6907380d641c641d872b90321caa7f6c5f90efb3fb43be4833815e09ba301c56b0c060ab4295822f0e3e20ca188c343062141be1a1868106213e2e0be81cc9eeb13ac2154e438aa2163271ac21f00e60922712ce251f160ecc7ba4e2587720eb47cb4e1b9c36389471083f91c85389670d8e3507ee389271bc3b90aa20daa71ac3fd1c3738dc71a84031c3541b636e86d50cd531166228c51099e3122835c12b08c93f661ab85a91fb241927c8c3ff07f63e42834c03906d9419e0f281ed02c5419610f807b04910db62aa836c8e1b101c2aa85a706a6087c03980390e191f3640c87cc9b0707940f681688e9b20643a6482d86a610140cc8fff203a1dde3e7874f8f6a1d3a3b6c403080a360a346c5370a721a3239fc52f0a621a32314c20f0dfa13e42ed8341015e0bbc40d8821110e21543ae877d110a1cfc429906304de032406585f70bf209042b3804b00e600c42d3854d04921de43bb881910ce1c64416876d001e14ac117811b0c52078c369816d0cde0c42831c5db068202bc13650618de219cc2e484d30d5e17dc43d887d109d417e37a834aa0bb13e437e8510800f029c00380530059405e2a99016a0b7180406a80fb04f241663c48746a0af40dc38186eaa0ab050c07d505380f6091a3c4c8750f1105ae76f85531dc1059e0b381e702d50ace19f82b2a0a319b43e3504f88e22a9a80fc33b203d413601a8368a09711c455e504981060fba823c17f02f60fba822c7b72087221c3be504189f214440d0903f903a1d5e43e8756a07b04ac0b4503b8bf240e67f687eca06f19f433d8548a06b020c1f850338b6e0fc41f680250d061522818c1db019140be33f84e90d8140b60b984b0a057176c2fc502981060fca813c4e9204b0cdc361502389f2084480f851120431efc411c8251045407e108834e86eb140c1a1868b0dd507460208374839f073c0f281d0a02714ac80985cea03b035407e47278ada01441c4466d90ee1c9a334c66d0dae19a280dc6a10812173a80cc7d10f89405e35185cea02b14ac809c83f10ea20a2808c6a10c35403e2d285cca01b0d4c1b6500b86d240262e790078f9221064338840a00b1a8c30d5003838a1dd601e80aa8e2f1c5c430861a8e1b09243ba870d0f8a0db2800c63f026a0b1a3efc7df10ea1f121b2c35306c93ffe2ab803b06d90de62a2853106f13ff606b80fc9ff718fc09a84649ff308140f1850f0eba221c40d474b90961d2a7fbc7df10ea1cba052c199081202927fac65d10e31d4c41288709fe719fc2624fb18cbe1984375478b86be16ec04683f081c7038c07081fa8d8b1e2443a885a800f06ac0db80a703f6038400346c38d861b543624007844602ac01681ab036e3ec2001c00700061e2a3b9c12905ba058238fc71f0ee53fc63b887d990321f621b9c35b06e53fbe36985f9110a3fb6443884c9fd721d43ef47d18e1a1f427f4c7d110ea20d27f3c25d1e153f962d385a51d193f8e43a87749fc315741bc47e18fa61f821b9c3cb06e51e8e38f87a28ff71c5c3fd4fdf8aca0e1a41bc58d0e231c4441b478f8e2e1e3a3e9c7110fa53f761ad83728f1716941ef437786b60dda3b5c76b10ee1e2a7edc35b06f13f661ef871b0ef13f5e2e78fd58fbe21d441f4fd38de217e27e8c8770ed51f9e2ad835b079a0dd238dc71b0fcd3f3e6f2855b1be11da643a87689f9b1e347e5c8670eed3f262b3858c9f8f20847e2c8550e7d04be0978133005904b6098812d00593f0e093812500593f0633f817f098921e605780ca83c307840ed867505fe1abc391c7a5110e21e21a6c33b06991c862ed86fd09f602bc1078511103620843918721101e1cfc42984b1019210042fb4fbf810a09427a3c1e703da073279ccf391e7a0fec7a34f3987fe101479c4c41955e312c2388c409f7b084c09481689e9305ec0bf83f29e833d047a484071e713d0620083fb1e813eee2038f4c9f7307a40f781cc9b930eac1dc83b51b913ede36d86d504960c427dac6db0daa05f41874fb380a63ec602b81fa9f5f00fc1bc436786a60d9a7d6cfad1f5e00c46ea4faf9b0a3eb601980371ae53e9e7d68e3f080a3e9a7d6c407080638ea7d5c2110695) (ReplayFast.packedGroup 6 0x92402591658e321de28b1c7e30e2545862c6915f8e221f1a8aec03f1fc144ce1a19132a2b71d443dd834ea2b315ec1d1515782fe139c0e6481d902220728aac7b50961454e1a681a522a31d643df514f8b92449a88ec171223945360bc817b0059447618d911ca297045c0a951499f8a1d828a3c8110fdd451642685f6a28705f4837472182ee19e439051418dae1b74360513f8e6e211a89ec25104c144ee37a831921f544e631b86eaa26f0f5489ac5e3081d44ce342830f22631824375512f8bc609b2896c7bf1046144a2dcc5b904a144ae3448310a25319fc27286c0a24f02bc2ed901aa24b05c418b81a4a1d70c748755123815e0322890c4dd0de61442882c31d2209447e1209062a23b19d417f4107869a1abc43087b88203041c080802ca07b123c81e511b80ce032a398c0a30b1a1c44398511984224352865d0cb0bed43e62ed90f8a22f00fc7ee50f98dfe43e288ac7510e79444e0ed90faa2233f1c289510f83ea0582886c67907aa12c2885c2170a4144261a590b902a5441e09682c8a20b080c26e90d4a2071a2c264510182520b1a868c5d921a143fe0588411076617e287ec0af21f70d3486d80c8a1f3437c87bd0cd0bed1d5e3ab875ea1eb1abc879c75b110543c60bb84b0a1df04a41645031a0620692876c55d06e143ae37a834ca1d305fc26350e78bb2103a872c57f0745438e0b984d721c319cc258480d8e9e20322fdc1890d16131a2fac5fb0d9217d286fc20321bb1bfc1a650db8e821efa86cc7010699435e4118784a1ab1c041a690d3a0421442868c0b1081d433e42985f8a07f069481f8510a19b1f0442c50cba0ea144a85cc7530f7d423e28890759046215a834c7430195417e2f1826ea0b71fec3e550558ce612ba829c1f502d141367e380caa0831f343b150339052206a816c71d1035408e38c8762a03b078c417501b819217dc3a1c74310b140462ab90b8a0170e342334ff98162032a7efc6ad0aa61aba314c3430c51001e01e80069fb30d7c8474fab89f23fe27c8c35320151c8626687208c0708743014e37876641d2448c22120b5223e1029040911b00cc82a40a5806e0292445c553202122262a9901a910f0cec811488588023e4243ec40720d121ee01a8e3690f301ec7ec4833868220ca43bc33b20bd0db61a9836c90eb0d4c826482d807620b2436c5a920a5219e27d902c90ab0d547ef482586be40ca40cc03b20390d3e19d834e84db0d041364249843e0922123c21f048d0f8e1ab83e29027083443c451189f214421c1c35507050e261aa8388856b0cfc15a422f843a08ba116c21d045909be1a0826e84d30d0413443df86ae0f7a135c34104d509f6110827c84f7088413d4277844209da3e1c33b1f550d2e19d834a86930cec1a4434786760d1a1b4c35306d110d61ac8434870b0d541c2438786aa0e1a1c5c355071510c61ac843088670d6421944ad89f612b2258c4fb0961103e27f840e8ebb1f0c3ae47c18f861f023cfc7c30f3d1e1e3e187868e871f0c3a141e3904a078a3acc8250eb11fae41287ea8fe320943f847b5904a204a3a0c8250e811d4e4128752801f1ed400747b38f6a1eca39bc7b50e6d1cb63da872c8f271ed43c9471990321c623fec8190ff9214e42a88528f0721543c1480190da20023eec86d0fb9037e43e80de90c321f443d481190fa20423d3c87d0f4d20a644388288e3b221c38e480f910e203a3f6c8870fd91e9644387a48f2b221c3ca484b9096218240bc84b102d202e425880a8f5f212c3d747a190961e8240ac86710291f8e43387e28e67219c39945e590ee1792403c877100d1d9643a87648e1721d438547f590ea1fd2369c88d0da5212644886d290632224369482f911e1b4a415c88b0da520a644286d28bcb21242f2452b905e14aa3b3c82b0a551d96414852a8ec720c429541e38eca078a3b0c76303c51d763b381e28e8b1d840f1471d8eba078a06fc74501bd003e38e800e8e331c6400747158e2a003a389c713001d1c3e387800e8e171c2c00750c980823f6a180c33d06010bee19e82fa85fb0cf417e42ff867a0bfa257c4fb095d113e27e844e882313fc20843dd86ae0f721f0c35707c10f6e1ab83da886f0d6421b450f89f2143a285c4f90a15143627c850c9fc30d6c7f050ad8a0642b2851c2112145426e1a1909a9fe7140c7f950858a0242127d7c35b1f5d41ae282906aa11708948455079868641e2841c3612105431e107905ca03f1c0480f50658b524192823c35f208d41261af9048a0530d7c8144fff86a63ffa81ac35f20691c9e1aa872686f300fc1bc41d186b607427e0c4e91f8143160208372883f141c20f44c18a0613021b8c35b06e10fd61af83f487df0d7c1f743ed86be0fb2162c34505890b261a282c885970d14165443f86c210fa189c34306250c361a1830c86170d0c1854235844608d27dfc2251f7d11061b0844087470d741d144698a0a11a2233c50508cd1196282846485870d1416142c7868a0b1a145c227051509461128250874b0d741d243a186ba0e821cec35d07390e7e1ae839e87e30d7c1f843f386be0fca222c36108891186282846088c7141423145218a021482264c5030991131628184c48987140c26144c78a06131a7a4c35f1e9142a61ae90a8a14b0b948524ffb8a0a3fea800c34520011f9e01f87e6a0b3)) (q (ReplayFast.packedGroup 6 0x49bc43192750c3549be2ff926ea4eb1a8c939c2591a0549c61a98389043a218c3b186150ada159c3218d0b1a3e0f1c2ce526f8ffa1f3421b8fff205312a41fc90291a1d49b612e8d24a4d734a42ab8d06a4d30cc414e52678a7214c42ce5265a01a401c2e6526385a60b545bf52618ab21672802c5ff2009298e16882d514c534e61a18d38a4bf172480d525d8712496e114823ea4b30d0c2d88d38a4af169c444525589560f82929c3b322d9494632b858c99ef15942c547e18fc20f7a1c4ccf704720e22927cb7b05a62f7a926c53f04a1492e06a80d7249333f48fa8d12a48f07140555245806a0dac8288068a4871f643b14aaf8e2e1f5a1c4caaf0712490668f85511a0d0e26557838919ed48fe3cc8744a47b0ba4332523b8a6e175291cc3330ba948de14e8297246b0d0c1a2922981ca0a2a90fc871029d478e8ee877d10650e266838d1f06a60e243e887c524690e266838d1f243e342c1d5838919ae00ec86087cf0e5a335c90f8d0b192e45b40a0823719fd0e2668392291a3e48dc90f8d0b2472346c1c48cff23c634a21c4d21f1a16341c68f83ab0aca325c694804d0712111c91d8d1707a2193c611523b82be481a91cd21f1a160eac91c8d2906d61f2c42591e319fe0a3c1498cfd1a061804352861aa3c719448f15239806a325a91bcd1f10761f341a9923590f6325a914c2e90db61b9433251a7881a109a8b6c04d00d534e6040825099d701cc0504cad8a2a10aa654c5370469328e1a18c9d8b7602341284aaf99ee487c1a28aaf0a5a152c29785310ab6157411a8045003600746518d2906860d141458cfd074e08843008ca91a3e342c327834304a215942c68cf9193a20d2654c3cb1a2d32762b283551939328e67b8aaf068a14b411a80111fb932763e8876510aa16a42d3840d07e23562620d16d0b1930f62d38764955f33dc64e8aaf195a1b9490f81f708d6119c1a28fdb0022005411a8ca30a7241dc654844918612aa66208c3d234e2aa2656caaf241632b266fc5a907bd2abe64e8cf70db60d14372920b06e20f349148cdf219233ac11b866b1a7205045478a7305a22aba919caaf245748ac5ca4cdfa192337c918c03319ad337e90f8371079a48a46859231154e052411b8cdea463050c68f92211a5148be00a8fda9883111c620846f08ee2aaa916c53707e148ae16782d317d948a60fb81eb2192058a64ecc9d19ed489e06a8ccd244b42c44464ccd8a9e3332911c7fb0fad28f623b847d147928fe51f89e508e22902910c54f0c9e38da698c4ff0176078a697c7d30e1d275e4eb82d113b5333630091fc993b487c0fb834303d60d143728fdb06e200440098015005e010401f82350a6e14e412883cb08ce058c83b8c9d199a32ec6658cc51922050c2248ab2993b1b940fb84671a16335c1aa8c9d00e6488464b4c9d86aa41dc64e8d311a5e48842248095146148860268343068a0a2c1d38cf919fa0f2c10f80d51a2e1c2c0a1872500d5487e1a2921d8afe016c11a521b8b5e40a290cc01b0155485e8a881a2a42b0524035521388261e2a908c44918c9483e2b28382a41b12cc814520b87960dc2904c0750145481e28a84a2a40b14542505203802a008c0555201862e0c745e751ff8a2a13da8fec64f0c311d4e3ce8753029d47ee1e68370a3f3145427751f78ab60dc28fac343068a47ce078860f051547c62d785d4a3df145425351ed847a0a5a5c1cc0d05a62e0a8f5c073014538d62d38e34a3d30edc1b551e7833203f28f2c3b30aca01341c451e38756159472151e18ae60e8a8efc6010c3147762ed85f6a3b70cf433a8828a3b31bfc87dc20d21f5475e3e08848a263183489851d58cea1aba8e9c5150845474604e82010349473e10b812b0a421b5c23351cd8b060f4289ac0bb2269472e025803500d641441b351c98416053c3a8881f0a25471e0c4868b098947163838666a3871c1c8dd51c1a1b60d3a8dfc1710cea0bf28dec32d20dd46ee10a8520a3731c048dbc20f0a2546d63168123056946ce26e81a4a3631e643d451af89be43d28d6c271053543d618d90f4990711f42388c82850304b40168281058d46ae16981170c4a0ad2630c47718c146868d08aba9bb7066c0ce8ddaa35304d42344fa3899e29827c0ce1b110a3e042038fa2a34f11f462051a581de03ac0fd4fa19f4238fc1fd8f8c9f4f3e9c7c451a388f6308a8d0c4791541467e26c84db16592e4608b8119172146760be83270391466e37a867309a6041a8ccc34302fa07ea8cbc17d0621452e033914aa2fb048c8be51958f4e1ee28b0d16106d1450e1979142a1b3084486c50f18cf243c23bfc17d20f10c06831877f0601464e27582151f15464610690630dfe410c3db834ea31f0804378809d229d45164149144a06308043a08759206146367e380c8a2934524064502d89f211c408c902d0a25462e025822e82a7019c0a95121840a44828c4c6730d5d45e68bc81a2a30f1b7431c863f20f613128c2c13508cd460e09584668f3f1e7c4244b61816202bc5b0518186c20d7c261517f82fa072a8bec62d05651fce3ae87f2a2f7060c0fd51798eb21eb23bfc7a70efd45de2ed8229106543d60b8867521ea06928bac7510e8945ce0258567204545c6095900aa2df0cf43d2871d05fa044413882c6a2db1c443b3516b814245a639b87cea2cf) (ReplayFast.packedGroup 6 0x13e298852f0a9614b415b92850bfe035c297854b0a5a0d640278247044202dc3a687fd111a3ff40c6819923f20ecc0268c13012e1c62123c52f0a5a091c3fb87f90fa61f8c1ef84011d3e0fc4209840d1d3a14ae2b283b3009a0e1a1efc52d18260ecc74e83a124ee103474f80750b4a0f7a123c435086e111c25483a307e63a7438f8e9e816f218c2ff91fd0c32190c05b87470fea1d2205bc8630bfe186432286510c86013c30d86910d1e222c8fe900501ae0d647fe80fb031a063c09c813b048e1fec05b8ea523fe3a8a05bc791044209e405b827a848f10d421b91f9088e12a41bd84a507e638aa05bc2ef067e1bbc3b880b70ace012c116852b0e2a02cc2d385c304a23eac7488e8f03c3145461a40b78ef20ad43cb879b0f4e1e0c17f85a700e614ac12387150ac602dc137404f8bfe035c1ac8d271a463aa4943827904f64814431861b23fa186437786750c8619143a487ff0e9e3ff407d8197032a063c0cc813b0d5e21fc440879903c607840278651056948162ff80d70e9a1ff44468ffd01f610d478581990272111c9028f10a50f17fc06b87910f121d343fe885b111a18643218748a00b40140cb88630e9a3ff28fcc435086e111c25483a31dce47e477452858a5a17fc06b928710b6218c3fa874d086a3ff407d8447032e4a140a083a307663ac41468ec2a50f14b42a585ff01ae14bc8fe86190c8619443a487ff0e9e3ff407d8197033204e4943828d1d6e47bc75c52879d9247bc76552859826027451047498bfe035c21a8437088e12a41d183f31c56129424f813901f61d24336928524a63bb2942c88b250a0ecc28a8ee8a50b304c8b684011dc538ae7858ef31dce1c7e20083b318250ade7158df3056e17fc4328619200a19446f1828d1bc10ade6f985ff01ae1d3c38f888d1ffa03ec6f6818d027205046f082b705160a346f190050336216c6f787f5086a10dc22384a9094213d428b86810d790ade14f82b71bba4a0e2b3918a9c5717fc06b8e2b01f61d1c3a487f50cda10d422383a324a6379a715c1431bda04fc0a0813b027217fc06b928307664a1421a8437088e12a41d184a107e6145471384ab1c554a163fa885b0c3618646f986a10c8647bc6f752838bfe035c14c829b05d20b6c18a84a518462f6c5c484470c9619141a584350f761efc3ff87f50f321d643a7879310b60acc7fe827b0c3644943508df2a4fb49f46fa527f8aca0ecc2c6527d9e32369c0178013002249fc06b852f0a5a3c3493e83bb08023bec1f983f124ee12a42068eef0892013442a9223086549fe06b852f0a5a00bc009801106b249f420084091df63c4c1f983f124ee1454254840d1dde15941d9804d070e25dc3ed87d70e9e003c3fd8097086603dc2238139094149f606b8359182626141d98eef0742104c2068efb00ea16941ef87e90e9e003c03080fa9f9f10041ef437f8a5a00bc0088e5d24fa3c5c784802f0026004478a852f0a9614b47e78da30bfe035c1bf84350ffe1fd43a7885b1ffa186c445818d0d1e47fc787437f8bfe035c1ac844707463bac0269283182626141bf927f086e12a41f98ef700ea1694811527f8ffe1fd43a7885b01f6186409c927ea507035c20084091dee3c3c1f985150952128421b8139250549fe32184a4a4fb49fc1d1844724fa3c5c06b85ff086a4a0e3ff92818e9e03ea93fceeb24fe0ec46d1527f889211ac2168c1b08c604ac550927d8286368a93dc40706d149e636e86d70d7946a631f91a8a4ef14bc2968413074249be00d83f09faf01d42d284011fae0f7a8c9c32f232549661258185061544ee25990829a73212c13d88190636186a689c3f919a52f3e875871d0f6d1e3610191528b3f0fe42d285ce84bf050c03540cf90be341c65e825f2276340c67e927719ae34a42ab8601019e33e465192591a72343c692859f07f21a8c80b861b0dc3212c42140cf9a5218042ab803d1a061b841a186db05e21e3406780db1a26186c42d878904ee49bc0e286bf179d49be68182f119fe323c1c4834316862ecc0878af704c6080c09c82eb24dd344e1a186a51a36071457b831d17651e36178860104f61e443c687890ffa3f2c42d861b0d461a946928d1b20ca343c90d84a9096610dc689527781e60a6a93ac3210e4e1ec63ec87b0a4e70b9c8f7526f87120d0c19c82ab03c61efc1738a7f151249b637d834ea277096465e4b798826020c25983ee809f087403b804f001d097e67e8389054232f489d85551a4a496467c8b7905e2097c6814b7986860d145bc513b99fa0e241508c8f2276036c06c8339068a2cec5bf8a03015e08348a4513b87120a841a183451a52180413c878910b6186c59d8a0316fe2de4057820d227549ae38f87ce90bf217c69451f586362eca42fccbd24da47d4689926b197a341c42f923519ae0d0c1a2828b019e0074937900524e549be01d85ff06a6216c431884b0fea1f3421a836b088e0e9c93a926f24d949d61c4821d0b3e14dc29583a30ada342a938c70b0e8d217e936853f1a7233e4298853923ea344c2ff8353071208742d3885f000a492c66b82911a061a8c30d927110b61f343b2900d06d615b41fc83a71a16343c814c4130849217e29f8d3919f2169c298853923ea344c2ff927519ae0a4468186a30c3649c442f87fd108210dc8149016a4eb14fc8fa8d130bfe))) (q (q (ReplayFast.packedGroup 6 0x397a981c3d50fe5451e2048e1ea21b44348a39136a60313240f68468a187082c08b90c2a1e743cc0d152ff8232053290fd21f0cb5430e861850ca5fb09fc80052fb826a0b2a97cc04d23ca4a169428068a5ef0a2c14c41d5a58e07523cfc33f0c5a1e7c8da52f584fe0a6a979cc7708fe30825d3c2d5059e2e9a978c4dd063a428a977c2db05394bb613f8778a5d707b4165470f822e4a9a336c66d0e1d434e26384c1030641da3e1c70121a61f0a974c6fd0a254b9e37e850a9c4b1394263441183be10426e4ce251b914b961dc83b31da54b8e0998234a5c311c463152df81c604da8bac62505a619727a0d175029d380e7a08e031bf20fe46fd438b8ada0e2a7cdc3f906d93e660c481810889374e09a82c890ef1234335422d9ba63e4c1d68f9a83ab15b411641d384060c7443b41a990221ee20d3c1a71ef60ec47c641a7875a0edc7cc4155834e074c0d4415182aa07540a852dd8f324a9a640cc89159a11c464052db98ee2ff41688b9ea5b33c546d283b91dbd4b5e2398ab2a213082488452d59dbe37cc1fd8ef89b9f373c63b52d383120c4a95ad2b51df23b7c1fb8f10a5a3100c6f24ff58c4a3fd48a54dcf957211f46384dc99b9e37246e052cf80b211641d151a1a3464682966c625022e4072965c3f91db14b2637c820b08fa144a95eceaf257a364a666d26b19994b1e3b887d90e4d4afe95f92c71b2e0ea46cc52c787620edc76952c58802103a961ced307f23b8a960cda7075a3bba95fcd9f1db20eb477352bd875a3ac295dc0331b2d4ae61d983b91ef5428e85190210f854ade312865ca56b4ad476d83fd1da94ad61fc84031de94ace01a806920a3414443a4e0b9c160fe470352b1a5623b542008de4a563101c1fc8de89c2b0fec70a52af8c02035413d471f8e3e0da294fc0d5251121a6434865a800f088c00351558dea4552816c20b20593e462aa8f90a00b154c80251e38bb6478a8d9c2052365452e103914aa1fb083487e52998ade4a7a8c6c20f231942c601c90b0999b15446664587806e161a7e7c0391f9d167e2aa859e9a630d0469851a388fa468a89bc0bb226d44360bb910ca247083489150d5841e43528e7c13125311d260948748a37f123c8e75157863646fa875c20321d540f610a91569f83085c81e487d86a621f243dc35310f521b610f886c8f871c043e145038a063f0292ac55124a94ab62ab91e8a55712cc1f951858c7e4612954c56f0ae21baa953c62505654a960118015037e02aa951c17f09894a8602c839ea53f16ac2ac8548a53b15dc1d0529b80aa07ea94cc231059123a6104814e91cf239c4748548a52f080c106820913a526ee4dd847113854a562dd808d09d20fca87fc5d901621efc3de87410fe2214c87f80caa527179c2a4518d815e463486348878e02221a948c0b10bb21042947c08b09760fca946c7030cc545ee281917aa2ab134c3399189233622040e99154a5170bac0b2512584064492564c2d1059e2b22917c4410a6248ba944c60104f133361d590c08fef1fdc59346c581aa18043628ccca50f00ec1b587c50f12035413c91ab21254a1639687daa2bf457c1b252818aca404a61ec21f0a9a30f28afd15f1c8521161a9884524ad49f60188e36a4cb1f3c39b8ceaa1cb43948065255877221d2911c2110e020d3c81090a2a40b0eac1b551fda1ca0da23f9c7f3081d47e63f8840e906f20dc42e45078a02141c2135169a0ea17da8a9d1eb22d20db2219c7d10fea10d4219852707aa0e0a897c0510ada0e1a7fec5ff1f563ff2389c7130fc6025a6c5c20b0df2143c6c5865c98c311f463050bba1764032889c119041611c437990c30a1d43963e7873701451c5e38b87caa19f157486450b187f6403283cd2810f9d211642287cd10f902e62978fda816b02d405c870a9f9f10148064faba162186a562c2c705920a0c561c2330a911d8e3b18fab158613745624fab89a2135c5654fa3817644ba07bc77701ed3a7e2418e2b900e1f1a69cc0d70bfe408a52cc985069d28fe37e90c7147b41d42fc4985a19e1ef24bbc0e7088121fe30080d506d61f143e787cb0f121d3c69c47ff8b5e0fb23fec70509d646ea3fcc4df013a0804378831d2226454a3fbcb2d099e2c923e9c68b03120c423cdc31d063629fa083c6f50ce6041a3cbc55524c91e4602d90e48ef30ca483c476394b23e8c52d474985c20b2238fd15f0b15191651e8a3e845b0144116461580ea0ffc92a45c3a44610c22c3c1971ff9127e33f84c0886f16bc1f843df954e11f461a43818b760fca027c03f00820d8c2ae836f0ab6013a1bfc2e9094d0ade276817f09ed02de0bf84c8809f004c008837f009e361405b8dd4848f159c025822c816f397c297854b0a5a0d6473085ff016e394c1d083a324ee10342238e550b4a100404b8c13130a1f9438d83bb10961fec3b18e590862161c25484ab0c2a30e472d868f091a13b205bc5ff06b215941d98977182610042048e551cb60fcc1f884a9081a14ac3eb87d310961fec3b384310b86111c2248615184a396432184e5093d025e03a85a51f9d013e297854b0a5a00bc00a80130022035c93e85ff009e36946b980970ffe1fd43a7885b1b4a17fc7fe861b23fa222c0c6868f1b3e47fc6d0409786b210d421b844709520e8c1f98d991b36159403a85a50802304c4c283812045) (ReplayFast.packedGroup 6 0xdf63f8837ca78b162432e53c38bb24e8207cc5d901f14f0605891d8a77f01047ee53bd8b6e0fb29ddc3330d8543de7d1913501ff1fc43c240f98dfe43dc1a4400581fe001407c45f187aa176437885c909a619cc2f888570f6a1fc425893b983b6103a9dbc55d0ba94ed65818bb106362fd25dac319166d2be657c8bb4a74f1bf43798c0ea3d300cc8f45005806e40129c6c24b274d4d1e2da9346a70707149c651a38b7e468a4b8c6f912e14d9e1039366974f1bdc5d34e258cfe3892986c63926191c3e169870ea55b00d4956530b8c724c2a6e9c63f1ba51dfe197877e8fe713fc3f9529da7064ba2932c41925393e7e35c829c98cb3e2471d83fb1f3d26ee9328368936f2acc6328c7291cf239c4dd88f291cf239c4758477136d239e23e846f11cd4ece2d983eca763022418280ed031515be2b785eaa75f0e348c252e1a5c231c29d6c8150f914eae26a84db18d14ea65a18b49062e2b729ced39d1bc54e9e0c29362a16f155c01d90b70c394e962398c62a5cf080c9cf51698dfa45a497345f38be64e02970d2e11571244e4ac83171225423e37e908f0bed4e7e9cf9380a74709fc84d53478af217aa9a2c577083217aa866d347268917ce86685f2a7434e7c86e4d7b9af60eac6c05399a73236829cfd0cd26e5337e03d8cdea73b3b041fd8ec4a73742b421b53999b4e365c6b98d85105a36429cbc073043e49c2028c05120454e562ab8f16a727012c0268e74a127035c8495391853a4dfc14b538f8aaa154478a538d807a32029c5c54d1e114e2672c81411d6d4e1e7e181689e4301340258f20a6c300ec80852d78c1e4d828d1c55502d529de96b8a7697a32f448d1538585aa2aaa9c1c6fd1479261637f898521bd4d2e1e7823ea43f13446194c0b85a6487a5d2cc0b17494cf610482d52701468e9a5933c983746942204c0b85aa302a564c5890bf129de5508c1b1845251e108820911d523d6564894705aa29da46ac8d511e946868d091a3156d4e0637f834e94e7144454b48df85a20b5453948d591aa0b5446f5075a0ea17d2896d12d203d4dfe072810ea6fb0eb4716537ba346468454b50cb8dfa432a996cbff265a2a4a9bcc21126ef1c04289902121b117ce37f85f2a6eb1b64371866498cb31942388aba98c3433486e4ab398c22acc55b4ac585b64c6c5624ac385b64c6c09a8dd3261a2b0a9b9c6ff0bed43ce1ae835b07a12f469a582090406296a57ccbd106320c7457c4bd197a20c5c59946af8cea05c43574bd78ce605cc26b84ae8d5f43cc3574ba595e20b3c52f494795922e9247ac94711e92bf65eb8319063a2bf25ebcb39062e2f5a97bd2f705394dc656882cf175540fe4f48a1c9f0707b40fa808f1f853e062d9841507d9386e107903e910b386c7c08885081210147c1503f813a136c81f422f80a208ba874c40f07a643a24f4c9e913d60c6c503511d8b924752391c72322394dbe0f38520a6db0e3423450e989ce43a24b8c6fb12e14dae26f84d518dd27a618c831d13d14da62478164a6cf08240ff89eaa6cb16ac2ea5363864a0c429a6c2110a2542f62e985488dcf1ba4373934d217a08d28b8c49322e14d8607884448d77139435d535f821241fa97bc32525ed4d76198933182120a72502c6df0dc60c94500c27f26620c3a1c5c0510715275e50289d705aa0b4c5004a05943627941678a04a6b70e6402e53598b4a404a8d1c1392342468c23f8c1e8c8b04e432253578722017290cc01124314d561418610a6a70cc408281c8a60713fc98153018dbe1b8c9804cf7875633da605ca4f05a2292a46ac8df05a223524b8c6ef1815251e4b882cf128d4d46192827f24b14d3e14182969ec71bec1a54bb5960e2ed418d8c0a9903039c0874c7d9c1e3d8c1fd8f5095eb0c6457a4abf990231f455f8ac698fb11f423b8c7c957f11bc55f4ba78df21bec6034a7994f20b4454c4b83974e2e0a9a6c05726654d2e10882050416293a9a4d1cf05014c8627e9320a68f4d1c1da83bb1b694d1e7aa83b71b794d167b58f51077236e260dc47718354b5e96b847508fe319296bd2d715754d0e2da8250a68315dc1ce53398a5a4ce2965d2cb1de54cfe00f801b002208c4096805ca35f17248d74bb7981e2c2418d8bb69717046408b8b8aa60f4c4c9834f1d8ace3c7299eca9703fe2c1a99dcbf717fe11cc5ed52938ab24a4a99cc52f0bd54cde26f84d718854cd62aa92b2a6671ba436f86e70db24cca208c07f00fa07ea1bec62306fa10442275333a10208d2993cfc3264e00b2559c46f15651de613f8779266307b416350358b6640d28d1d1a318e535f61dc8d7ca65f008c087532d88fa2fea995c11716fd428e16a847d09b6428a391c72323a924c642685f0911f136c44748df91be0b4c49853298fe21efa993c10302c14c2e16e930aa64b10e430853238fa613ba96ec5390a7e17aa90fc1170c4a487a3a2d2dd0e894c8631191daa63f05f4193931d84fe0c3a98dc223044e0b1219ac6df0db20cd435e5179a2ae0c6c0b89178a52715bc2ce4f658bd24a4a7abc287061d38567b28e151ead4c6617491c490e321c447453178b124ada98ac03d021d48f636c86e324794c4e1b0835d08c14c4611383610c1e1522987c59b0cd54c3614182c6a56f0b4495b530b85064402984ceeb075a3b72983c12f08cd4c167288e5507f2)) (q (ReplayFast.packedGroup 6 0x4524a5088e5237e268c0918773127145260b6820d02fa254419e949902fe269427d8091229152660578922956725944c48ab3294626d437a949911ca082404888bb136217248938922a9472acc12e86c2a93b11f4238949d136618cc4d154a186ba0d8408b8119292d527e05888baa93b11ac238949ba626268aa4cc2130212072a889c41f084d2ace8c089a51e8e073c0e680f3021207f410a88e512ca22ec4d4949912a22acc4da84cf22260b3416a82cf136624e49f7c27f27dd444e1ae83612226268c231846b24452ace4d488e506ba0d84976868112720b3c35f86d70e0611a44d889b315664082a4cc1cd042a26a445d9181292a2692a4bc9392352268aa4ac98913621c84491549382f204140e554918b92423a96ac21323314ac695892d4a91f11e45ff44bd8dd612f4a39548d8d6a1ac4375472386361c8aa45c413086d522626684db1649356620383fb1ab116ae2d585ad0dd52f5619881ce976f2ca45fe8c7125e231e25dac7030cd52bee5db8bb515f60c745ea4bb5862e2ed2a43c10506620a6a043c085010e16f29c7d38f1dbe153476e54859e1219447865483896613ca1b2c55506c9520675d864f1d7d51fe053932e8323064406980fca8fb37c40cc8e5c809f3f740278370a8f704ac319849508c94bee31f92faa8f312cc96b52518ace494290ac04b2429170e2e191e4a8ef15fc11b9001046951d620993f6a8e7181c222448389061f5a9dec087082e0fba916c4b927790dde93b841306ee0044009922d074151c620983a0a8df12cc222546d893a059aa35c21702520b840b451c18c6a470286dd0db018d4f163118473278948fe08b923f0e1d51a6100809d224d3fb62ed8fed20c5437e18b90dea3f70b3c9cf41a582e20c6c0d2455b8ab647ea923c5590ba944e601e8083248d14162829138a8cf44c4145525f8de2497a17dc5310ba9075e0b882fa819b2e0c56640c7818e075c06653e58dee1eec3de886b10a64f9432e5465867e045c3ae481d83da0c3a3c6c6f502e6135c3c644b1899a0f54288881d0961518e1e2841e9eaf1a147ab511d8de24472a30c5510772491283ad075218d40e681c9136a05f05fc274902f04ba073251ec6350cd5257e2ed86fd147a4fa24aed2d72351238e4af895d0059238647188e1005905460a8915b8412456aa2fc35b289a0b5a9fec0dd27f9517699c9364a8b716bc1f954598b22165c2a454578dba0c3a96fd2df03f5515629e85350b39514e96b8296a72b15449ca545198f62ffc5e6c3191799513e5538c3108ee30e2a26c5410a661752a25c5370a5e16729f7c635058d21c637d811910e24fbaa24d14d0391474e24c816685af1454442409f88260f148e9400d8b4e0bdc17c8601054209e4006800b01b2180ca24809f040607fc16b409f813e0834572544983c61efc4179449170a43742e554498dea1bbc16c5447806e065c0515445841208344f15443a17a1af2a20c5a70b9d50fe58c8c3b09ba30d2a1ec21f00e61c2a028c21d00a145ae8b58874a87711248f25439a0322152a1bc55d23e150d601f80aaa0434fa48109380a86705fc10a84e7039550c60579148a85f18cc23054298ae60e720c3c1872851220e095821302c51aae44186aaa85b0624345830e9107220c3e0834ca85718cc248900aa853060c016542785d6059aa12c70305d6199aa11d043223d3fd61698ff4869745441a5542183ea11a2a0fc1ef0991507633f84c8a83715cc23451038312440a9c1d3831aa5506634186870a91416e2ab905aa65f004c99754178ae218dc2a45415a41e3292a09c5ad0b5e1302a01d4030861504612e8cbea81f00e4a0387df06d116a630c880710b90f8e27f84fb00f616a41f1540d8fa2483c6a3540b88a2354aa04c01d021d33d66b2938319e9501e27f84fb07b9416e1b5905b086313ec27e85ff0861138627d84f909c1501627d84fd0bfe50141b644e18d421382a02d05b0861500e3fa8804a803202c3eb43db89fe13ec2d283daa41f13fc27e920e8907202c24143dd80ea0f729ffc04d07093f8e7f18079049205d438553fd8c0a09e2220c4b7088a110431b918287c316941f053fb892a4f7a3e1c6a30aa6172a07fc0bb01fd1d1610887c281a3034c06880d50e894fe61a286350dd53fd623f8ff4870302341c053f780b64fe27d9cfb304694c260cc8ffca5cb4fdc9729308a7f315fc1d053f79b46365c1d58d988c0f182c30386eaa7eb18dc375860b08d1417e05d905ea25b1c04108912ca7e718c43178548a0571bfc409874320554fc61a781df0f761d440a9514b841a0b3c8ad914aa17b174485e50b9841a42e2172c63505ca47129f7c62308ee19728e0c2e521dd42e68e080ca82a7081c0a94595a1724e022c7c58f0b294fb636e93eb89224a329f4c6fd236d4f9e1f3841e8b2b165481b46598dee46dc40f882110d6214c32c93e58d9e17e29f1c2d5203d4f8622e805907454f7e3198466887b10f42645153880e454a1fac5af07e94f761ce934127b715ec37553d9a55216721bec47306f94f5e383849b0a414f5611b8160a74308349d053d38bb62b229e8c20d06994f3e1988109039d4f3610686ff21fe0d3289ac5db0bee1df41374ac98dee2b2207fc5e3226a03fc137437d8bb21bdc2c485f910a2215c400837ca797470406453c9825205829e3c23d02c1) (ReplayFast.packedGroup 6 0x26f42e483fb1ef51d5ea26835b06c226d44d889bd0b923822256c4ad0eae25e2256c993095a15041ad835d089225e470c83f9076a38bc71686b9248d1d5e1ad835d06c238a41d48e1c80573d6c04e82011c4e1d5c0158271134a05cc4bc84fd08e626cc8528939296e248c09194309c4f52c4559890b136a248c8c789b08eaf1d5c663c8e508ea25e23abc4210eae23924c9c35d06be0d8471384491c611d5e08c84fd09960d7c1b089891362264c45d89990402027405885d9198e269488194b112a226d419e81710eae0692663c17307aa331c3f94f7d936611dc4724f5b9eb626227b3d49d13513d6e4d18f4f13463d6c47e846b295226cc7b0d44d06ba11ac98986e306be0d8423181f5083e07b436e84c9134a26644d889b507aa17c42e4864f1f4923f623588fc9eb711ac4d1931306ba0d8423186e306be07d420f81ed0dba1324828833f02223d6c0ff89a5133226c40b983d52946527c3f94f5b88d61e544724f4f88d61e544728f4f08fa26a27a7c46b295226ca706c3d521cd0ace1fd8f6680570acc01589a2902326a423888e4805700ac40884ad147f132c4d4846d12f211ac4d8835b06ba248c45d85db239a28fa256c46b095a23f63fe890a895b26d44c484ad06be0d8470684f52206259418c88fc9c1b3834235835b06ba513445d89b112f2248c37885c9034e47744b28743102538365598421289a26f44d283d5133138261fd8f86937b23544cfc5c9136123561ae835f06c223524c9c46b06ba0d7c1b08475121625e455987fd134a262421089b5136251344cc85c907aa23567ce84491f2920464de8993133e2622256c4ad10220fec46a49bd8566268a4cfc09d1175264e1b08993089237aa4c9c35d1bcd24a67be84491ee523561ad835d06c23d3c2248f4a90230d741b08e09089238323f7d21727a11e7604e918c8d5b1efc87544ad86ba0d7c1b08f5b08923d82225c3d5068244dc2f180bb0fde1fcc408844b09590ace235835d06c246a4a54879511aa1ab423594a906ba0d8423181f506be4c4c371841f133e07b436e84c9137a187c088905105661e743f88993226e24a2356c46b2626187c1ae8361235252a43ca846311aa044482882b30f320cfc356835d08d60d8423181f506be4c4c371841f03da1b74264861f134a26644da84fb0ce61bbc41590658bb226c24cec5db133941461ae8361235224e2356c46b06ba0d8423181ed06be4c4c36e84c90f2a52a48d48939136623944d2833f293a13ec4d487fd121622ec0ff8173293248fa2a2c20302e6068a0e3c6730dea1ab2015c545038e11ac015801906ba0d8408782910f2a268c75084491d391e561ae8361295515162a2879505313f368ca91568f2b0b3418a846b1f9a2394a509065127241443ca87b712ca08241a3506586ba0d848d482df134611dc4d95051856645f430f949a9f9b0b341ae836105d60b744b289b312721bec31283490f761e64159917d0222118c4d14545a0a2239414683150a8a00ac7e684cb08d604a40b28217117626a486a8964a0a30ccc2a2802b06ba0d7c1b09051136611dc4d191a90516440c19384f4a0a352744d4828d08d6151401591c50c6a3f36192828a83e707cc37548658aae18049fe879310ca186213dc6350589037606e82f104f63f348324fe782fa0c2a7d0c027003202aa719d44d139b3e844e68f7f0802387a632cc651c663dfc1ff8e1e939b0fe44e64fbd9de60fec6f64e3387ee101471949cd880e38ca2e3c35b06ba4afc2e3481d84fe0b1416186dd1039270611a823e928b1c1c88545c78b8e25e249ac1ef29452476828806a92271b7436a866691c31c0c33345c792ca0d741ad83d10b8e238448982cd215e04a42cd8945123a24d24a2c2d1123a264a470c35d06b60f442cd802b0042009c00c8913123a238416a8992923b0d6c1af8ed91de60fec1fc8fe71bd9244e1ae835b07a208f475b45c792ca0d741ad83d10b8e27042c18701269a207c413886b0f82436480f82cd0b3608e44e692b727c6251447890971f7a09fc48945c793521bf42e3934d12c9171e37e835d06b60f442c188211f8a214c2fc85f50bae176c2ec835b06ba0d7c213841f123a229405685c70b92083c0648fd7080e3dfa117c56d045d52de19f8341122d50761af8361283952d605794b3841e0322a58c4e5093d52be107908ea1e7166c87948bf915246a445f49c5a95e271437e89cca95f1bdc37c89c0a95b23ec8d4890c893f0d7c1b0849ea95704ac23141a5813a0692a54c6332625529e13f82969567139c55954a586ba0d84095849308c54f5e10b93d6a29318cc24693129eef07b40f381ca956705fc8c049319f1e370c1d98f768963242c25889a922925254559817f134a13ec0be89510cf20cf40f781e51362528ca5294a711ca26c42df835d237e4f5ca2689a31366422437b862312f220a42c48930a94f081c45d54a591762acc0b6817d12a20cf40bf89a509f645240e781ef1362528ca4a85bf29325294a50810911c952960f1885726e62592258c4b112c9528e1ae835f0bae176420f899889632acc0f788bb229252540bf89a502fa254433c816d096152561ad835f110a2622258c5bf0e02083c1ae835f131226c426684b11332107c2eb908ea2932acc0bf89a502fa25448a489a9292a22ea8a4cab3035607941ae88bb12ca)))) (q (q (q (ReplayFast.packedGroup 6 0x206c821891912b245dc11f40df8bb62252030c7030cc9009e0138533053e0d6c03082391b2e369c00c864306ba0d842ab80df0c3217fc6ce40df90b61da46c6822f1b3101861ae8139003214cc31a836123520b3401585c70032199438384a0804f009c45280671235009e013806106b60d7411c92e480cb1b7c35f4061804e08a409e814706ba0d8429991a9095a38244a688b312f613f44c180af0056176c13787851046078c9f4817702e225fc4be8ab31201009e44c84ad00320b34299827b04e204f40a38141053e009c2a082511c120d6c4568489112622cc452806500c208fc4b285831192037c1a883ad1ce50d461ae8e7481bf13f401583511152090c13188bb01be462c315844f10061f043ae82f321b9037e27e80190c860d441ad835d0ee21dbc38c884b02ea1d7c06f8ed31dde10bc2ab86189177176c117877111aa1c6442b817503c522a61ad88a9075a3a22454c35d1d1514ce4b284ad1c120b3c49689331152245c29988130412006401587391f8a20848dc8941229224ec27e81190e3a05dc0b8893d156623ea451cfc7102512b64b282cf095a24e232dc5c9226912b645d865b12ca0b3400c827f04f608a431a87790056228c25689a9236e206c821905f1245228e4518922919f1c1c24b930e9147006413f827b04524fbc08882090056417c3c087510b8e272424b80f3029a22660338978912b08a4137465b859a00641ae835f27de07d432d89988cdb0cec0b98bce8cb7281420f4533922e02bc454450b8c6a0b22258c03512390cbe3408705065e13ac35f40198032262224fc62505a2196a08ecf391bfd012636e86be803326cc4d886f7009226d400c8951023a248c197818d096213ac4d4802b0996142c44c8e291175047602489b506c20d7c00c8951220626941ad890b09aa0cb408e89a909de081424f8fa11109127e4d885bf04ae423c49a91bc823b01244da8705121626c400c89510d0226cc71386c10b7e095c8de93a303de24e4a51896505a24b9a024c36106be00644a89103134a38b44d986ef133e26c433984fb12460d0424f4019809226244cf80490032047471689b30dde242c55989a509f619d419e89231362127e2ed9144823b26cc02486ef0cea0cf471689a909f204720d3d065133a247a08ec02b124622ec4d893e90bb640ca04ac2710531012602489b4803300644c48095009223f204ac18d1f410066024818d0a66009c2a0801901561754024818d09ee5252024c1a7093e132ca0e816d06c2140ca58833d136600ac70d890f11461be4107850f104e331c04a804901370e9c215409589f20d741b0902d28ca52b2024ce1b06c2069c28189011146331ca58890f041e00ac4d986f9093e132c28788211f8a206c48284f9112a50740b6833d06a2233ca52890d0e3a032c0648049012a026c08e866d00d5386e0d3941d02da52c44d989a9131222ec37c8e1b062e2592719c6f70b123fd20d3c989034e38cc70e80270032063405589b306b60d7c16b85bf1176248c4d886f728d138ce0d3890b09d60cdc2584e3184124e02716c9b306ba0d847164e2f8dc611a2716c6230c4a525a4e2c5db1149069e4c489b1134a26a433c84fb138a0cf44d9802b099a142c41181a7105e176c49141a78c4618940d38721091138ae7f4927e9c530d443144e278a2a3872499c93300ce22a270ec02b0b8d38360588e0c9c130cf41a08918998f02bc47c4aaf8a9e2abc42a49cd841e41324e4c32504fe0a524dec2e726b9268e3f887b507aa4ee487049938452417a4a2c32722fd23f6015835b06be517c71948bf815e249a3cac2d71399181618d909c89130d741b088be834f0d741b0891723522492015c46b034e1e544de846b06ba0d840d3846303ce00ac98986d70a421e547b388ec834f11ac0158605034e251424448118e0e14820d3c9a311fa181401580270032069c244908901562042244c9a9134611bc24489b291fb23f44d1846b0056470c4d4846d21e625e247ec605031a00ac4d181a7132626a425888bb21120c544da8965084226244d8820d133217249e14811a89a5252302c9a3005611ac3028f7d1022331c383842112ca148494b833b03ca07a48c088e50232242c4d889a511762664a519499131205cc98146059efa00ac23591c3102100ae30289c9134623f401589a8939300ac4d4846b21e618144c989a2895b1c0437a89c8834f25e423989b2805700ac01380190156262423587fd289a18144d18e0906b60d744d889b512f2172425681a707523732704c989005602442358027003202ac3fe8421136226d445d89990bb202c44b2820d24bd1e3618e878c8c0b11aca5486051e9e1ff44d98f61131118167d0802a81bb181406e4a3f842607240f68164937b5274472499388de26ca244c48911fa268a244c46b21e50d9e2448e2b06cd24a6176946c80573d6c0158a3e91fb11b44bc48d58dfe17e23abc5db124d00ae0158f5b289a26241ad835d06c223543ab88fd080224a470e48d586ba0d8425688d507f638e42248e2e805700aca5884211312264c4de88ba9327264c4cc49bd88d61ff404e890a93273d6c4c983d5134900ae4c4802b117524a62248e1891fb0d6c1ae835f06c224a23abc40707f2264a256c35b06ba0d847c384491ef500ae7ad835b06ba00ac25688fd0eae513422489b1136a) (ReplayFast.packedGroup 6 0x1ef441986c9069d036e13e8227044a036c84d89210682088c44f8277129622bc4b680af0bb61b4445882f511b625bc10a8705040e1bdc817896909f605dc33c92cd05fa24ba13bc89f1242088c13b86d1116223cc46589cb040e176c2a184ad270109de13b846b113e089c368853d0ad6227410482d527021eec0a388a705b60a5a2b5c53d044612b410686cf124114f636886fb0446231c477820d05aa0d3c3dd814712860bf616d823e84ef09f406d87fd113e248411189ad0bb61b4445188b105ea09dc465856b138509de45886d104fa036c3fe8227044a426c29e82fd27021eec3cc88a9116609dc44e48a99152248229ec6d104fa036c3fe8227044a426c49088bb12a6230c475893f05aa14f416d919105e23ca245dc8b3113a22de16a847d225922ce49085db044615ae2a184ad203d0bd645886d11146089c11280db213625ac4a588af11b625bc2b588a505ea24ba458c227115b0ba414b48a588fa4b241698147103d0bd64b58921015e13e42ed8341044e088c97d853d114a259c9f4896f205a188c17a881a9153254c46188eb23220bc4387489f844e47b213ec9091172258c13e89ac8ed71c14894427d840209f40eed0dd03ba248213ec27d062e258a13ec227044a036c84d80290446005c3b5892b05b609f23b5c227044a036c84d894b0da2235c167895712420804367c5db0d9d1b4611382e7052d1b3e2a193808c4f425c46d4595a1b24114137456b8e021bf44b642b5929605c447f4205840a417213ec295212e043a06dc92111520b3406d8973139e23342ed86ff041a0ad206dc8a912c6036c106820905ce227206dc9630dea22a41668227044a0d3c06d866f0d9a19d418689570a8622aa06dc8a905ce036a0eec5db0a85036e4b186f511520b341a787b71242036c0ee827d0bb60b3415ac543069d09f616d894283bb24841138223118e229c2ed92fb113e229445e88ab2642232a06dc9630dea22a4166834f01b61eec43587bf1242077413e88c7113a045c69888b705d2232c2ca8147116211f421088c284fb0d3c2a18921015e0d3c3df834111de045c0f18d3109f2266c4df90b90842019c4c041dd92420d0436885db118e23bc057811703c5036e3dd879912c622a41668921044e08940ec816d0616036c36785db12ae0c6416d8943056a099474340db844e08940b6830b03ba076c3db904312c61bd44548921068209bc13688290ad622b4459862d0c4e09f41138d951d32462c3b580da84fb0c6416d892a81b70bdc06d827c916722f42a189b8915b1edc82181db124209b4113822502da0c2c45688ab06320bdc74c48ad844e088c97d87b72086076c490826f06821bd40ee8829044a05b418585431286255c15683191d31150e3de88530f7e1d04490822526e6150c89148a9844e0a5a158c7b720861efc1a080af041a20cc15881e285fb0b3c16888f2848b0bf412282fe914b089c11182e304f5228e4a3896b0416236a44fc22704460894186830b0dba4baa44cc5bf04c1150e2df8350848b0914301453d8a8e089c29a8543044614f497d889905ba0b7c4734899844e088c97d85470a6a150c29e909704f6239a17ac2f51051225609593fa9127214c11185d9100717e42c1823e8fe70be415582ad20391f362eb835a8057083437f802a8edf08349c0475f8ebe241c48a88ff0b921d9e10693c28ebf0274100875f0bb202c49e0925f12e51d7e4d087f912c11d5e18c93d08e5719fc35f41c789ae071a2eec4db2231171e38791b122ad14ce0c4853287af089c1128329213509de23e814682eb228c8dc4147822e1d443cc814f0e1e03cc8d6413d8c020eb42b68557006a0d4c025821d054208bc3b8876f1fa21f6439587cd0f1e1d9c897916d00d20da494482770bba0f5c0588147027a05d43f9459588fe4c5a2a0c0830ee903de01d80f706d501462b680508a7700d47c84533844e0894345831289431324261867f09ed0d7694b834686b71bfc52c41a7834e36d41d98f54834f0eb41d58dbc805743fc9c0402180ce42e200cc02b0032069c174897900420d74758802106b60eb475741a780320ba40108d928057069c01585c70032125c46289650056171c00c849d092e23b410489b10eae008445f93810f6e410c2cd82e9047e08a4137892686c308242ca88e886bf155c1b542e58dfe452a0d3c965004200ac896402789360b92010c9b112ca00ac37f84a104224ba441088530042069c01385f880431284015896504224ba441088531f8a4ddc18a86ff00420b3400c854106ba0d7c01385f90bea175c2ed89c50b7e107c05680c901220d8448b8635214a09847df830714010d864b284a1042200ac974882110a61bfc01385f9138a3f141ae835f0bae107c05680c903ea00641b0802128f6176c492881b26ee13e419d82cd02461c749af819311f1009e013858306b60d7497244ad859a08fa250c02b0b8e0064010849b1351008601088e48913176c81c9372804f25e400c8027093a43ca013c021113e25940158021004e23b447893e91042214c7e2881b20861bf41079377062a23448ee9063224616fc217c24106a3024413040278032125c70e4021804e0b3400c80210a76166c4e080190c6a259401380190056171c2cd8497095a0b341048351003200ac4d4937700c20c644da4351805622b44aa87010a26)) (q (ReplayFast.packedGroup 6 0x259e3e992d68d0f0f94343941f083d259638284e50a4112de22d84b5096e258e375850724c9258610b812b26d1256e20990a892b3015c02981fa92af153c90249558a9e3f224a9c5572181206640c877706bd25460d581fa892b18cc24a8666929f02240fd48c985b623224a6c3f107de16dc262494b8c661244335492d925a252c0a481431c99252e6c981451b0924b69c48d9e8a0f141c49645778a0e15da2d5c5070b5512f628384bc9293141ca3949478a0e4b524a1c5072919250628392de927f141c7d8493d8a0e519a49dc507183524e628393f4926f141c9ec44118a0e1042303c5070c0d24d628393dc925f141c7d949158a0e4fe2488c5072551243e28391309213141c8cc49078a0e4692481c507226523fe2839080800f141c00348bd8a0e22f2071c50701c51bae28386ea83f7141c0fd434b84060c5c1a5909e91ef23b433348378a9e20dc30c418f81a6063c07e48e395262af418c8a8491b7155c85948d78b261522469c5ff187923361ab9358918f333411748c18d463e4245cc9e313c211bc4f2472788921c9a45ac601043522ae30d8529202d14ce2998b1691433ffc01d907891370b9c4db4897828638da449c2cf1725213e8278c308f5730ec2678c3289a3134426e8c468f3b487c58c479b8aba482a3b0c4450ebf19ec35f45018686140438286810aed0e867ee8371002214b41d0469589b2221a2e2c6e30db2199a299caf515fd0db63cd8a4d0632293a13aca6708fa2db2139ce2b23c9086e2ab84030d421c5c1b6402985160a343e9401f81b6007c0148333119900a600f80db06620ccc0148915139e1a544cb402981b60ccc4b940258f7a214c37885db220a477413a85f8803f1a3c10d8273084214cc00f80250b8a26fa012c9210de6083c26c85111042214c397875e803f036c014801f004a005c4c583311206441447142738a66036c18a892104e62634198891112da027437a90fc84e724842ed80db062a00a400f80250446005c13987611206238c4ba89850b0616244c782e9047d1d8649085db01b60c548c785c9274223fa299c0db062a248445a88c70bb61bc42e490610bee2304427853310c222ac88e84df066222823afc0db062a0cc449a89108e63136488c472f8de217248ee46958dfe036c18a8921013a43f233bc72f23d5192631986668c4f0d541d9890c8b8b24842ed80db062a271c2e493a112d50ad62e4939e8563135c48741a58402137c0d242af89b61e7213ac5c50bb6083c48480af0dfa13e41a087bf0f6e208c3a0904327d2144406580c920c609bc34a8031077601cc2b388290c921cc210dc2af04ea26b410d80db062a09cc3af8902855f086c06d82af066e241a157c92104ea02bc4d6821b0bb6036c18a893911fe1bfc9d091d927a21efc3f890d10802240a13ac21b114209ce19880da843722e406d8333135a24ec0c6821b129625cc4b082b509fe1bc433a8201124202bc2ed834104e6236c17388930c4e1eac3b086d3055e455a139c4ff124202bc2ed834104e624bc2bc811712de1d84174889284e713fc49080af0682089c11192fb05b6259c44981190ec1086e06d818d135a0c54490875f015e176c10d8223130a1bfc9d091d927a2160c2a6809301321efc3db874120861e94409906304de012c2d38567047e0ba416d82e70cee0ac444b894f126e455c139827520450ac649080af0bb61bfc06d831527a21edc821826f0f7e1d04409804b20c61fc48ec809901264e84100821b09fe4f34868929106ae0ac40b8816f22ca38d2158c921015e036c18a93d10f6e410c13787bf0682078c44d88d70562234a44dc1170232240233bc201124202bc10d895b1342226c80989d1129223dc0b884ff0cee15e249dc32501b50ac615891da92730cdc06d493589ba44644b649338e6a058a496c059253524ae04e9030924f0624345832526390c3e0c4868b238e110c187492589b24172491d21b07e616dc360491f8426421c0e4491b817e00b248cc329003249e248bc0a9014e04ba487c17320aa06a40e940018002002c07d490da4860e1a485c6f10b924622484c4d929212416103806720d22b22480d2c7045d097e019825e8aef15dc9ed4019803242f247ec01928b123ee00c944291f30064a0c48f38032505a0c3c019030d23c600c944891df00648a6458f8032163a476c01927e523ae00c910691cf00649c348e580323e0a46ac0191589234600c8ac29197006499f48c980324d22462c019264d230e00c8f64917f006494c428180320a02080c0190201001e00c8006917b006482b4847803240da096c01902591cd600c8fc2825f0064097402d803200b22a4c0190a911aa626985d90b921bc433989a311021aa2052c0a50d421cd439b884b108e186c29488888c4f089c1118627125d22ee113822305ba425a0f9c1f103e522ce378914e916308341a747578dea1d5a0e3c31d038d22be2ed88d49153016ca3b48a78dee4f12451c3fb281d08461089020913f1c049a6489d893251aa3cfc5571f9d1b9e10894448da3020ca1a443d830610f2367c701274d1abe19493a286ef0f041bb4579867e4b322b5c31b0d5d150e37d93168a7b13f43cf44ad87664be217ec5790dcd0bd60bc935284fb02fc9ab42778c5e4c620eed0770a05036e45c8963135a083406d81dc844b083439c8fc52086) (ReplayFast.packedGroup 6 0x41e683c83a29af735ec129942ca17b2f6c612831d162124062248900a167480457b4a319462277c23b8a38a13b0c9497a509b8b56491a5ccc1171731423e9d58b26a10f2fdc5ff847715253e1624893de95b7176c2ec8ada9eff28c451a89df08e240b2795c31917953c9e7958f851efe0374793504b98ea412c6334e698506422a710cf170d423c3a6ecce691c42066c6ec508195fa2c2a734c19d032e39a283cc68d0aed3fd638485aa838307b47fa41b5838206d40fd506989ee50fc7835065830e13220dec6e50db6198a0d8c1bd036207ea6bec6e31af93ec64ae84a29e7300ec85f4dfb805a03a60748fb09bf31a9c7894a3d8c76211a1fbc7071479047679c811d1bf20fdc6fd4e2583ca3892830d2ab0a7e51ba7bdc4bf1ef516de1f985b38b6616da7a2c3450c6a16aa79fc52d247537e679c8df89e6f3cdc79f83a91e8941762e989ca9e6f0ebc1da8f36a0af30845508b5317123f245ed50558e061afa829cdfd0a0941465758b0514aa2ca47e48adc9cd738ec0cb8e6a860b0c14827d24d0515413619989bea07318d41405037a00251e48d44b8380722e0a819c381285a3272818c6e30dbe18444614aed95da296c5988fc915bd40be18e8bac95ef2bdc5968319160940b650b92231469408e5aa8c3717c62e3c7e48aa6963f314c5f6831d163d408658e8c51063a2faa17dc53f05f537a66f490211db60ffc6f2502187ee0fec6f74de99bd23b542028ef4a02b3acc6f083fb1d5d3fd60f381c880170edc0054fe983d2414a336c2030cd93f261048fc891e3036c47849578076255a40cc03b1031063e01b818e89a3136c268490b89a6242a24fc6fb093d110616a84409f57163c9f648d18072454a343c63f11a11a163428faa8d07179c343443d8d0610f27f1c4b30a5e0fcc0118531088923fe11488fe801b0cf400647ef84021fba7e8c03522d519b627d866c9f9f0cfc91f4fc98bb647ea438c21f1fc5034619f80d0888311dc43840ef81de1102140d31b05013f0e4db8d1696bb2d7456c831b16813e867be8fa1164d3eee59f8b4f06362b5a555d07b099123ae98d88ea8b97401c2e54a7d87623cda500c2d505a229f247ac8f51401224e4498aaa9f670b3c5ce4fb181da07ea7d5c28706193e962378c349f43137c63a4285850a0c2a7cecc7517920c645fd4f959bda10047794f87a91e2f6a5dfc317177d3e0e04482509efb14248cf943e9ef7241c4a44f7195ce0c745bd4f6789b230027b2c1f708d1141628286ea9ec3022c1f74f5f896a13b27adc203069d3d3e082810d00590d2637d83489e97042c081802c91ff0e2447f4f358aee1ada799c1ed011e04b2797c8ef12813ca614d919d05153a2e071810e9d0f2f8c9bc8c349c7b09fc6234e39986a1e76a44879c970700ec6ea4ac995922ffa31dc63b17050f7e1ef8c389b1711f46c5405186aa0142705ce391c15266e283899b03f538e62008fba9c6f136c4434e2d8ae21902715c36d14c12a9602e88ee83231d3c0c8496f92de2a9453882d115192e36487829a8c1b183414b496fa49e0b3c16a8b8c91bf48cc4b788df151d25be4b7922a9c5322e48804753822e1d4c8d54e278836030270fc45b0dd5387613a8b689c37155c8d18f189c33020c20f4e0982162312703c63f11913806342868911f937f637281f708cd35f636e8d7c9b9b118c3204dbd91da198a6dbc5750cca18d411a4d7d8b7a22e26bdc68b25a534f630390768d6f141c1d146b38d661ada666c2df0cc9213e4278c349837306c6bd83b926f9331e29c9076994318d416f8060988f0b748804c1b9c32388c1d98d78979f01342b29022972b2fe45f184cd17f52e4e50b89df059e280a282c5050c7615224dac9b518212e164f88a17146a4bc451d4b838726160259eca1714720b445014a01970228046044b1788ba07ea267ca33099e28ea57ac20b13b52b265958c7325e231ea139c54f0ca209ca562c8f926491ade35b86ea958737f43278e0092df25bc1698b7c95672ff455c82cf173d29e66398c7b09ba2caa535ca3908fa28d245cc63d0c721522322c6451171296647c8187098d16de2db86ea826f07ec2828136949b367c78483b91db128162b288369343384c4d08e0694030b4c54b445f80b2117a4e3c9c714023dc43298f6a9403194432b8f6c93cb2cf41678a6a93c3341c65083b91a79274610a84a6939f3eac07e422d845a4ae46e383ab1b99272e4768664934705640ae81fa834f069c4d18f4a939338f46be8e1e938f3cd4799864f1e5d271635f86dd1387160442349bf93521b7403049b98c6a19924dacb8505a62a724c7c98f1c2526ce22a89b1894213ba4d6c229071207ec096892e93531c0c35e49a583de07a40e548a58dba1b5433240f7914a2dfa005c14323d203dc3e7800b0e5a097a4d1cf5f077236da4d0c3b91aed267e47688bc933b0a1c14b499b88b20e7a38fc5510e3d266676683b91b29265e96e88be931f194470b498d921e15224c5c8ff0469262647c84c0819b2e0c53c80cc8a17142c16485710b39260e8e38c9c930304bc231497fa80212024bec80b09010c0e181830504c112fe25f81f292f723e426349798b4a0d5c2a985ff202a403a0c2c185030200b222fc45f22b125d604583f292e715648f8496f859e0b545ca496d88f644b24b5c1e9221d25a61a2812903f5))) (q (q (ReplayFast.packedGroup 6 0x3e748cd8c688617073c185848b207a25da185cfb91e8e036c251870908a6114402e88ef005a073404781eb097a1054213428984b609740d381cf051e043416d82e902be03cc7dc8f4708d608f411b80db0b7e0b342e9830b09460a244e1845100ba23bc86181cd17f631c45b481fd24010c2e06d87050d7e0f1436e830a9387174c06d8a3d0d7e1b5c36c86110c7600621ffc421242e137c5948b0513e21d9c59042cb825a0b2a1fac6bf06171b7c4e141a788d608f412d825d0b7e0b3417482db05ce2bb40d383f50616415c8288d87061a45fc7a182e500ce135c55a430d9b0e36ec6ec83b91cda065c720430b84ae096c12e82cd051e4cbc252846b0b7e415c1ff830b22fe3d0c4f082e509ae1bd455a914b17350b9663c8c7b157a0b949f28e30861716fc6dd8af7061a0c2c36e81ed08d2291681185c7a91637a21ffc60b08a246621fac1a715da0b9c16d82e908d608dc12b825b04ba16fc16683f507fd161e2c38eca87ff0a6c96b83ff0b8e1d8c2c349e19652295456e8fc915d51d8e21087632045161e7d68e5b1cf636846f78e911db63bfc06b858700960d4c9cb45c797a22e145db90a1219608442ed8b4887eb0b34079932f08d6096c12e85bf07fe171c21083f5134337a48114763a6d63dba2e3c46b218642821ffcecb22fe4a5c896835d0f7642b45648763028e2e720d3caed05ce0b6c174823d04ae096c16687d307fe0a6c138896715ee504c4d084a7094a069c6128b89177a2a8461185c71621069e0d389e108b24d1428f851d127a008c00e8e2722f5268612d82570fa62bdc765825b04ae1f4c57b85bf134242b425149a189163e821ffc25b04ae1f4c57682e705b608f412e82cd265e481457b85bf20ae069c6dd89a120460ffc202948b1e990b965228c1115a232345d582e5148d29162c48ba9181e2b3c79d8a44a40b1f4c9028e38a42f300463c8c5b0ece28ea902c7d30b7e2bdc76590ad8842485c81184df205b2ca452a8b0515b64d9c9cf4e3995ee3e847654aed85ce0ba411e823704b6036c2e98aed0e0a1afc36e86df108e48142c04aed85ce0ba4235823d046e096c12e82cd0946129c14491ed15da38e45934aeda75640b404e8dee947b1b7c51e44c1a4462bb2144c5d301b619fc35f86d70db218ec00c8ac508720a3c14484c1215a3fcc021843703da09f4016521b861a0c2c36a81e50a41485e6008c7901f2316a7b7cadd09132c145948b19164212245924f538c0e41ea6ddcdbb1ea60ee47b75205878a12941cb8424977f2efc5f0508fa11e2c645f18bc1062e3b22847c4db1c7344b4582479d8f3a423c71c51fb98762f8c18c8bc09ea347ec61a8f51080a383a850cbfb164e0c7463a4f99a1421d82305c7d325ae0c34185860b1f3148062ed939ea3f730d48608b270fa64eaa8f6d1ed1869430e8968b7f15262e548614fa19f4250fa8fad1c9225a4caa8f6cc3717c6084451451eb87a20e3c21351e985f6420a8ecc3412861473604e80c681bb3bf47478ef301ba3a8a8dcc64f1be146c63e984f4a35b4b745c64ff19fe208ba3d7c7af064546961fd8efa9d1b47ac05180751d19468e36e86e30dca14124bac5af12e9467e6f68ed907f63bca8a9cded080a3c1a4b3c96723e541fe7658e4f0332378a6e3c08d060e0942643c27f1c7a1b741864c0589b2133460282d5190d35e68a985cc8edb1db46e384091af1247e83f891ea3332bdc0d3518991de0f1402e491d806a012c48e4dafa25a30d22c5c04b0ace162a60dcbfb173a0b446394903920636bc60d5107a312441a8cac2172791463642386bca317141c0fd80850059441e1989106a313042483f5181917243ba883c109123d41fe05480a70e6a41fa4a7c085129d306e481910690ef18cc43b493187461adc00d818a845b08b460d8409080e24c26c0c39d073e14dc93749c9939246046c083b51af146061db83bb1c4545fe5828bf909ae30027a1c9f11466135c51d4f3b8df6452a6d8cba1059e2ffa53ec453097928ae53e8db11e863cea4eeca2b142a0b544ee5177882e07ea0dac1b509ed2e5e2ff8aae95632fbc5cb82cf1561224e4498be88d571bd4355516582664592306c60d1b5945ae2038dc29c3301f470c4f43875a3d0a6c5c6251b15459605f935a974b2e945728a4f05a62c2a8accc2315420b545ed47978b4e1e5a8a9d00706d1453e01680bd07ce023a799c1f51e65312e5f493851895453601a8d9295832b04565846f15a1162e839858aa29302a405388eaa26b1044055513396322f8c18b8bc0a263181c21f4ffd849a4d8a6d7c24d0a9136b614b9229053929f66d78a7d1b5938ae08280068b9715542e5836a95f300441d148f18d463ff2071c1e711e1030606080e295172be41b6847d21010db61b68e2b153a0c5c545508195fa420288cd3f7223136fe1dd8dbea25307ac0fb8168872b0e5402e51199ba60e74950857b0591443e6cf83b31dcd441e8958548a2071bac2bb8640a2030044a044e0591720b12645c573257d31fe074828a92fb1f2c327897c8c3b322c23b8c7e8c2f1874291861695872b0c70250ffa1520f42879c38d084d36be1db83a91b5d43862ed90caa1b324f4145853126c943466f981971cbd43065938bfb062e2f2285fd381069e2e9c6445081a1022ee418d8c10a1673c0c3938eec95ef42cc57b91f51801) (ReplayFast.packedGroup 6 0x28e24ecc9f513e6362c4f3474593c6274c4ec89db062e1d12624c0f1290d2fa60868f2e8c0f1bdc2fb41518c0e05421c9c39320452f36147942c85670acc7ac4bbf842a07347c58f828d53193c35440dd81ba3b225ded20326292ede3828515078a0b925d5c0350076361249cc229071214e49718938975330e47d28c3086ff0b9c1bf4ba1814e02a40164b9b962e1b7c8cb4b8584520e247154101842604044994ab5a0f625dc29c897a8e432a1455b8ab515721c845334b63851243049d4820f225a43845fe4b21809a2aba58bd463084d2c1e935928295db07bc0f481c8946731545198bf90ece31aa572c4f71f42280c8344a5788fe11cc52b45338a662efc81782ef063614ca56dc5d90bb64ed456d831d16c5161e2c38ee095933b34764864f1da1296621090fe948b159c41b4a3d9236107a517c5db105d1436286912d273e312217ac2f51e511bce4b886f30dfa3232244c4890dd5246e05e891a941316ac9a286ea80cb1b640324a03a2a63e224f8c0e9127914365f58b4721c22fa2260cbd1098244b4286881f10421e647e294b3013a2c2c572870f149d13065e889f1019202742608b0693e31cf47e287990f7a42fc5c08c090e1e2a5a4f0c6d90b01012636b80489387065c72e47b1a7361ffa2f5d28f22ed11968d1846485670acc70b45c7837606bc0fd45c3847a0f4225acee31bce0fec769448991fe17aa0d3c7ff034e10da0fec5711285069e81e932e82a3420c25a8e1f1ea503de0d7810d0f6207ea071c0e3034e095c12d825d0b7e03dc11e82e905b60b9c82b90cd1392408c24482fb03fa415c166842b0a360bd479480f3051e3f9c471815108fe4bcc5ff8b6d1f922e82244c5bf1eea41441c9c09d07e90ade2e393a90912080c18b84bd179503de07181a70996095c12d825d0b7e0b341c9823d05d20b6c17383d120460adc17d80f7042a108427382f51e520a3c7f385c707ea08342e184bd242e466c63543f587ea277a2e3cbf916922ecc8868bf08b8712f47958c78897b4e7c2ed85d916bd0fd650b8a3714063f244fe40f7899613b421387d308260e344db8f7f18fa3e7410780f6856f0f4406d85d10d6a1ff42749345084e47ac209838d003226dc68b8fbd22620ada1c9c0e3034e095c12d825d0b7e0b3411e82e905b60b9c8119051087a0e4c27b84f508421f4c57b80f981f202746f140f9942e28dc07c8a2e87270f4412b825b04ba174435886b507264d1421083f4887b340c067809d06860a221fac5d10ba6096c06d85770a0a00641d2910123590e4e1e885d1268a1ad406d84ef084e47ac10c841b08260e3400c843d136e345c7de83f5056f243c2e34289942e27c418b8a0881c7038c0d382e924e507f64e184f481c7038c14481a704ae096c12e82cd046e08f417482db05ce11ac26580db0a2a0f1427682b7094612a43e9844707260a6c0e4896703fa03dc7668ec31d8e365476885ff0b8503de7ce88e3244603dc5ff4393820a043425e40e38512069c12d80db04ae09742e985d10d6a13ac11b82e905b60b9c25183932346010c14d8967078a109c234916501c526ce50b8a3b063a27c2144c1a723fe069c28a8288861b2c6461b8be318722f0437b834a85130b9c174823d046e096c06d85d3034e1ad42e884a3234613bc12e83c5084e0a24186828f08d2010c0f6812f07ce26ca4e1c7d315ed1ec6047812e8c232a6c568831d14bd171e7938ec88b0f46946fa44bd89da109c8b2914e8727096c06d85d30ba21ad48d184470d6213ac347818d074e095c12e828f035e04140868393046e109c8b2802d017a023c20a8943071233f46858d0319f20bc493a44398f620c821c9c45708a20e4c308801885131ad435885d10ba614541e28427094613bc18691a30c220a22186c5d30872114c144c01911861602105c2fb084e50ac83d41a7834e08f411b825704b6097416682e905b60b9c18681cf021a0a3c7f3820b04b609740e780f30b7e415c866828911c6054423f945088b72f3463d42898ffa10aa105c25b04ae3f9c12e81cf01e616fc1e88289041640f421090230ffe37a2105c25b0b7e116c1058ec9265a373c373939f0bb63872105cf9d11c61b3c10591f5265a373c23e8275069e28e40128c7a88b7096c12e85bf1386109c81189b708263192144c1cf051240f43fe91e885130f447a381cf01b6116c38490f30511116e1e885d3084e47ac13e838d082629644bb430d88b60b9c16d81a7047a08dc12b825b04ba16fc25e828f20a2415c18690cd033a272225ec5bf05364cbc215921b20ae433457b87050d7e0c2c81186dd0dbe171c2c0445b85ce0b6c0d3823d046e095c12d825d0b7e116c147896720a2161c83f819b033a375222dc3d104b609742df829b265e29121ffc3ff1d950fd61fa86e308b634f21fac5ab268a34f47bd8b168617036c2e988470d7d0b9606d85d307e90a260e780e71f320bec83d41a784b609740d381cf02be3ee47a3823701b60ba40868289094e129410a81cd11de01741cc842482a3238c0a88bfd17fe285c7198b7e82a3238c17286f502a20c640338a088513069c12d825704ba073c147810d020a0b6c174815f1f723d1c11b80db059a0a24185821523120732185c30b1fce128c0e780f31f723d1c23580db0b7e0f14234805d0dba23bc95181cd23da430c0fe8c7517f6)) (q (ReplayFast.packedGroup 6 0xa7414b80e5003e04741ffc12907db22e446a411d81f20aec6c1825720de097489482970b7e36b485389670c1241ac08e84c50f3a3b2c899907d14063ae460d8b3d08de195c83a8c62823b13bc4a184a1082a4b7207cc0f9056e10f41f6829d27220a5c867932f007a1fac13f83cf047e08a41ff85151d5a14348408afb0dee16fc21091e3086e04745ae43ff845216fc28a855d1d9a16fc21083ff13ba3b443288bec8abb1434840836d15f6157416a86f708424ed48f18adb01620fd456b455d8aba42023f5c3ed056e0a7421e80f922023cfc303c235269503e615b80f9053916c616282c308971b5c9b740f9856e10f41f685bf052e03e437687eb0b6208fc12e822911ca09fc210860721022ad42258b6117da02747088e0f1bee35dc87d84df02922a72303c9c70a1a2bec1b68adb23c6181c42c87c1267a3eea472c43d07da3cfc8808234917f275c04e8ba48b631fac07c86d5056e10f41f682fb0b7e16648f888bf052e09fc21083c7230a434c2d848bf9b5a3edc3ba83cd13411fae28c80f88ec708e46e940f9856e0fb421e80f90a4207942108763047e09743f5485f9b5a08d489593b721551fae2108f3f0b7e433c8808a59046a4bf43f59081156a112c6f1809d18711fae57b89c68ec70bec79f85bf003e166492388bf23e2240c2d684c70b632bdc7b78a3317a63b2a07cc3ed05f60adc91b90cf01f208fc1e88a5908424874a2e81511ff50ace75a8e6f1d6e240475840f988420fb417d82b7246e491c2d88973219e132c14b80e504e203cc21e85bf09ea4c543e990d90472374c07c82b321022ad4507844b1bc6080404e917918a503e657b902d01f20c32159c2b3289e3b242aecbe305aa0db2159caf713e6194c159443d87da0bec00f82b70932085c0b4812702ce22746d68e091f6e092c8d8908487db157415b843d21121744272842107da007c12b825d02ce042c47290ae887b1d8c15b8297053a03942e985d10e0a16fc00f860b219e440485386bf09ca10847b787eb068634dc21e91328fd7262c11f8593132e26323b1c7050d5f0adc14b829d01ca03cc2df860b219e440446f89d7174a03348538201013a1afc42f84cb131608fc2c185f510ae1d643a090988c170adc00f934f003216ae2c98233047d15762e985d1003e157445c8705079e14545db82330615157615b8705053a0a5c07290a70a2a1afa17ad33719090ade15d82b7042a096c12e80e3219e073c27582fb05b60bd2286d03f13d2284418b89f6856f0adc25ed0ed01c5112e4fa8a4313fe43e450d440b959e297418e8a9887eb080404e901a856f038c1e582b686bb1e6438742b785ce038c2ae82b70baa095c12d90c91fb600541fa835d0c1644ac0f683c108c50d761ae829a87eb096c071855d21920adc2ea82bb04ae09741b185bf059a0fd43e9909d225613d40f285210dda1c1c225944f210e4a5c1a787bf0fd641443b183930815112e27a90510ec60e4c71d43f581c615747ed801504b6432414d82b706bb0bec16d828a856f0aec382825b01c615748648fdb0536005415b86bf05b6429a15bc25b01c61574864829b0576139496b84cb0e0a174412b801f0b7e0b341e584211c560adc22591bd0d5e07b483384651d92513c843835d0f7e0fd4495902c8897038c2ae8fdb002a096c864829b05761c1468185aa856f038c12d8e2b057610841e5855d21920a6c27292d709961c142e8825704ba007c2df82cd056e46f4357816d03da419c232850d289e421c94b84bd16d6315c635844b18c5143681683931bd90ade15d80e31c5610841e083cb05ce096c071855d21920a6c15d84e509963f6c00a87050b7e0b3416d85ab05161b943748d170a1a0adca2745ab85b646b414542bb88560ba415d450d971a183c7b242e582f6023a15dc0e307960b9438480e30aba175412d8f2705360aec79f82fb26ca50dc12b85ad078230bc0f781f503f20c442d591f31b990aee1a282bb0b550b9612d801f01c615742e88237047a14340248b210e0636f41e182e49643038c1e582e704b614340328049047a08dc2e8868f04ae0974071855d0b7e0b3479381cf05360e9c00f8427078210342c08549262217f43428461136e2f447ae8db91ed62c847b64bd1936e2d8a286c5d101c61ad473680e3079614322f4d197264513062eb84c08a1b038c1e08427219e174412b825b0aba16fc16682db05ce0a6c79486e30bae17a49888461099626dc2868bfb0dce4e7c638450da25a45a45fe44c197a2143479583f5015e1302795cbd116d244b48658b4a9e53038c1e086b10d6a174400f855d20a6433c7f089b7002a345c5c6893d0052465c2774f27a19e038a736c01f0aba1e6c21583cd1b7938ae2ae920b003e1744381855b1b7930be715842a97a7135c90b4bc79fea17525dcc64f0a9e49fa591c3c107964612507cbc717722f4c3b38a0e956b27d45858b350ece2c8a51ec01f078228f4213497792ee05fc55a44cf899e28d25f6cbed189e1d9c6174e2b8782444a713c51d0e11387e9ca8ee10a9e3b7270ec55122bd385e19882f49bb302248c54dbb807a362e173810e990b313426a8c849b0f3ee47a3805c98fb0bec716909a98ab1bdc7f6410182021cd413e49f3879e3b2223ecb0516562c9c594847d0421276655b907515711d163a289d9142e28d451482892146) (ReplayFast.packedGroup 6 0x10da307d1b91be9182e5fd8f6717c51826104820d13bd181e1078af48bd3285c8968a348b770d4c1aa8f728b5b4a5c527408f9b063fa4047458784b6082a2b5c4df0ad5160636b89e085eb0bd43fb455d82b600f40ab81092269089611291228a0751fc80144d18dee1bc459c44cf8ba2267a105c2b7041513367f9945a8417082c02283938b3619a2060d32f0182043a17dc0412721082e12e80450b36127424b82fb0416229482a85bf1f42166c45290551d9637bc14b8af704fe0e4c82842fb84ba01142cd88a50416095c8cb934b04520f144528491052e110c9518fb920aa4dd424b86430b7e0e9c17d8b171b5a0f4c48a86ed099a13442678c450f56478c5ab44d1a3f63b2a266c4d1172a13347ce8c6922aa31d2266c4cd09b231ba268ceff1dd23c4c78785ff1409082e00f80450b360c1424b820b09ed0c162e884d084174d2c0228497084e166c9ba88a504ba0c1458b81ef03ea02fc5768db70e0613b410584c8860b01142cd801f0b5e0c14268c6b520b90c160228497084e4d2c12b859b114a17a427682fb07ce0a746d6810d04620b7a17ac4d105e90226044830485bf0b7c81c44c18b76371a25cc5090de512d6383887689131a247fe446589962212122c6cb0489116e19e87f2887b084c4e8414785a6051a21bc35512190f7631a8ccc87af088c4d6432f8106248a184c3d712310b9606d88fa858325dc298907a857727945a642b3834e06740cd8dd683bb23bc0e641a79cc63cc40cc8df681c303842344137884e246c15d40f78e0a13943954045856e01149ae80f681f33ee47a38aa5039903de022829d021a03dc00f825d01f20cbc3fe870509d6069c30686be81f3011407b8257042a3cfc17d923701f236b40be912b125e491c11f40f984ba04dc022829d01ee40f4a2990cf021a0a5c00f827f053e0e9c0d38ffb03ba08e41e382b305ca0b0407c84b51dae39cc4808ed885cb161ca278f0c83bb069c7fd81dc858303e49ce8fbd0ca6116c84341dd94b208fa0d3c2150a2a0f147dc81cd119623ba09bc29d01ee10840d340f9a89e47ec76440f7852e0b0402282572286097414e810d0b7e007c07c81370506109c082810d12360b940168391083e175c3748065099606ec07b84a3136e077475b41378ba6174400c8dad0c7a3ccc46a40f9808a0b0414b8257228609742e985d1053a041400f80f90506182430785030ffe04dc7a3936d094626dc75b8f071836237c4eb8b95099a1c8445b8c6c826f0a5c00f8045053a041416085d10ba6095c8a180f90506183c281945b00361ffc33d81bb0d6a04da0eec8f522d2033209bc539046a007c11f813703ee0f3c2328fc2826f007c086810512363d2420a813681f336b407c868703ba1ffa160c04504ba0b047dc825705f60a74082810d003e0c242ea91f10b5a0b948cb802d1b5a04742134309808a09741608fb904ae0bec14e90cf020a043400f855906120b94016823f046242ac5cd8dac861314bc02282c104ae0bec14e810d003e3d2418487d31b5a461c46483e7084d0c262ac829705f63cfca2987ff28b6006c1ee8dad06123fec4db8ec91e0e3adc7ce88e3180a47ea1eec27f13810b0612e825705f648dc14e8045003e06bc27687d31b5a0b0417d8f3f23e22f1c47c863f15550b0617d84ed0fa636b491b82970e120414086801f05820f242e342c185820af425c812c800f08a41c480068793246c213430989460e347d842bb884e07ce1e3841e823b08c4098827c81f322e42a488c30b2608cc1c78580811702bc7e7404581f20aec14b808b04fe011421e408b81f20aec022811d053a095c17d829701ca0a2c3e992371e7e1e7404591010c0d022e17d80e5051613dc3848f3f01e616fc0ae849318fa190411f892f02da0c240f985d71d963ae44d990a1295e1b3c2449020808b047407c801f0ba2174c02288b90d0e235409484a2808b097412b85d30ba203e415d829d023a0a5c0728967008a128c8808437011601241e7823f078a08d4234853903da46f4145408b8432128c14b8967214e11ac13885bf003e132c35a85e9234636b429c8235047e0f2423481ed03ea07dc2608136808b0a5c4b390cf08d60394079810b02b2057402286ed0db21b6c35a934b0b7e007c90e84271236107c0fd816d0116516c8e383dd0912378475c8b63080a3cb2244cc1b167a0c3404e888e87bb44cc743430d95d62cac1688b04808b057409c829701ca429c867846b0b7e1afc27785e91b5a4d2c3048539095217a426583a7045208d41c4804512b2243c24484bb0bae10341868de107ba2d8c6d543dd806201ac3928feb1d6640541ee430d983645a496d411d81f20aec14e90cf01f2047415d855d061912e61648f3309720f9c99c86ea8abb0a5c13f843d89ee38e2186c0f9023a097412b82bb05f63cfc14e829701ca16fc14587d3061a10f223ec239215608d221ec4f322021e7411a8ecb047e428457289b30b0641d46e7430d85f63cfc6c1912b248e217c11f411d81f20aec14e90cf04ba095c08e80f905760a7414b80e501e6440430590a7086e378418691eb13810c364b385d30b7e007c2c1859300320a1c304830d09961e744c484c50f6207b480589b7211e3d42186c30d0e8a276404e847c886f03e4305825d0d5e1ad447a88df174a22fc26d8dee823b174c2e880f90576))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d543f6880f081e1b3443347d3879e4982342c59911ad140637b86f118510ace0ff82010406276a0d3c2b3034e37fc0cb8e64897b3fa420f418f8b0e097425e850117b2305c50f86ff0b7e063c9e887bd10a647745a84501866604740848a62831f095c19980db0ba644cc34291bd0fa600640f78975084a230c20f85010855034e0699271031d2e56107911115490d861678360971b2e3437f86f518a12e365f586f117dd2e2e90684b30a7e4ef422292a5120d2dfe1e78cac96e30ee42a88b7096f70eec928907124292dc695980091fa12d8e0268d2f23c92d8698080b7083e1b74a1041fd8ab24a4c2ce81fd1e7d2d76a3e8f0e958b18dc56246e9a062107a331d0a9058904c609882c28a6b02bc0649115029d07e61e784248107024404180ce820351fc0554083a18a2d841e08dfd1a2e198c5ae838904521ba40fc803d219214d45b18c2f136e109c368808302012d8e36d81eb0a4226340e280231b752d8601e8fdc8cc72d7436d86e5218a08f43314b5d871208a43f3823e96af32a41284b2f8de21bfc18f4a19846646023bbc03921c903f601d80fd0eee40320b2c2130212127417681650426007c195919d212202a439a48e7803e239a24ec49d1431183e3078dec964b061c2224227844e328c0468dfa9643161c2c7c58f137d2c5e37f833b05a218948eb876e96272aac4df4af991fa229257ac15d02b244d2575c40726692b96454879095b70f149fb4ac78782445a546c3b724291cce31a8060814701cc7e58733108238d4051831b288129a686d876e92830f14253490188260f4223ecb1708550e4686b9062823b047419b829c85fb02a450d41379546409208ecaa3204a043419b80db020a2404016817b026e1dfc21583910a6e109c11f82fd023a11f2480c33715460714480839182f60cdc09b877f154641340dd842b035e041408680db084e246c17e83d1071a0e441c789b71a2e25042af934f0a910bf6274817b066e04dc551904d038a10ac1e284a3111e0bf494a826085fb0cdc06d810d020a05ec213891b037606bc09b841f05fa08fa531cf9f039d1dfe0d982bb8b0e43b20dfc2bb14c62d220d9c33702f623ec36181b304c24a540df90c9277e14bc1e09113008205ec7df877f01ca28f24f1c9e3152e29a48c88ac6837f0cdc47d81b304c22bb4361929502f6444c19b86c307823dd20d9cadb204e0cdc5469117074e1b0c1bc81bf038a06cc05380a924f204dc06d817b07820f2c983928d136e10fc213840d1a2e14b43478ae525de24ba572cf091e1a367c7738efd27262e5a56dc337222e1b0c0df81c5014e02a406d83cb126504de19b8aa30d8604dc0e28ab5847a0a7209bc33715461b0c47d80db02f6098494a823d053a041408681371ee92aae06d87030b22165c8c64aa5819252cc3444a4199123024520919116e12a8e19b817b041610aa2c7c0db0b1d2a360548fda94e33acc1fc8ebc8ffb0dc47ee852d15f11b065538c13187228a45018be283bb115c79a417b83ba05ea275c337228107760ee84eb066e09740e74469a75a40320eeca71066e036c3fe851f09d60424a49810d151a2a947a381dd02f61b0402d804908d2082c25246c1866e13ac3fe851f01b6077407c83c5154505ee19b84eb0ffa147c55281cd02f6464c38286c10cfa44f2552c4eb04ba4092551c4a522ca1092538ca71066e1c142758049277601842c8830a81f3036c07c4a7189d6409453880e2951b1c142758f9894e343143fe4a33a902195c3298f169437043402148d386b2234a50cc49b08551b3e367876e942309041148268941f38041ee49cf8c0203544e74153823211d40a94a05815e176c48242b58bb20ad2501c20700ce11fc37d82d527e242e24f9d39f0f7e1d043f892c50191163e2c789a88493169c12449e9807247f24f2cfcd21d5278663088ae93bb35646898cc891e75154a25855924c223cca0d49d99f4e27648a38f8c93b310142018e3e93a315cc1e3947089cf139c8dd49c7a0ee41ec075816493830a4c5e6490d921a3c747cb4997876e265a4d6c475165d26865ff8b7f17fa285c7198a92933f0cfc19d8b7a932f0ea46e5498d8eea400c8dd44598fee11646ec41a1840202740d049478d96251c6d1498b94a20c74546497792ee376c73549779cce383c0cc8f6892e730e423f8aa689a7134c9b58b2492bb368c0a18e5c928f0ec47754943962a2c4c23b8a5092473c3c1d98ee8923318cc946490d8aca15b4791490397162a8c0918a709203093c13048fb8db21b7c35e48e5a2a20682188c31115ed238e34087050d7903be8df80ef295523562bb83a291730edc1da8da290cb0a8443243e180ea0f8221dc43b094122de2d385ce911f257480048778796445a42fcc0117460b4463d47ff971e30e41688be282d7386c0b547f78446016c01647f381b6211c82a45cf8aa6173c8038ffe897712ec7b047eb9b2e0eec76e47b19c16385238bc5570e2d1eae3d58e231c8a100c72047ab8f563e4c2028fa88f5710242038f8e8e8b14e4298859d13811c863c8823e82f3251c14681cb02f20b7414546f38de63c542a98f168de7153c2a68f188dcf00c491046cf8b124f92052c55301491b2e88783bb075e3662357ce771cfe10046ee40e983f603a404446078dce181a344c6e70d12081c50c46898dce181c54b46418c02) (ReplayFast.packedGroup 6 0x85c3b94429a13a4d447a5438985d20c94a534351882636021a2c4070d4615a21a1c64f1cc10ce606d870319422aac7a288fc865b0cb447142a197c630042e48bfc84bf28ec51b85c9145107de1a08a2e83d728cca428eb6839b020478a41bd837a498c53a82d1152506f66d88aba82c7084c945400d839a003492e413d80ea16948b9402fa2b623a2006c02f027a3f74006402f82c60b9c0de8345001a04f41b88531008200fc0f582e9094a385c223813d001a013c8768041007e1454212840d005e11446ae8d631996097c673402f86860d1400a800d027a0dc4298828b002614bc128854b21da01040e68389043a00bc6778c9319c2398466d8cdd19e6159c02583b30b4e1902017c00d027a43b41a18345002a0dc4298828b03ee004c2978251005e0a84658825f196d0a860e68d291a3e33f4006813d21da0e2410e80d50c020a846a78d3505670d540398b6285430e242b3804b001a04f41b8854b043a097c6998d490b4e189a12fc199045f102458c41f7801a00fc0e683891922333c66a8cd11982334c662804b0c021a841d98aae837b0d0c1a28015001a04f41b885310516010401f81cd03ee1b9468b81bd14ee119c1d09277081a08bc6488cd519a232ec9138cc0845f003409e90ed008200bc1c4821d192e335c6928d0f0096492c0f8416382c604f41bf4163801a01040e6813d03ee07ac68b8163037a46820f8c35700ea1c4a0e6c00d23ee04f600683cb079a0e9c1c48229047e345c1c48c97009604f466b92310286097c92587290e9603ea09ecd1f0712159c68b828f19fa34a409e8601106d04f63278d28819f0acc9b385ac801b003464b400f8aa24582006c0cf1a0e0034920813d1a3e07341c483b9009600d41a9821d04a6096c6928cf9080e2bac0399255096227a43e7800f01ea0a4c66b413d827a07c40718cfe83e30b340e6c00d24b904f6067800d06860d4464e8d251a0e02444ee80391a3e343c6818d29192e0ee42d288c0801b08f46838389068a33fc64b813d001a345c894867f076e1c944b787d10ed20f1c685822f0e4e0a84924400d827a08f467f80cf001a17941e78cad24ce340c1c481f7068607ac0f88345039a346c0ce8ba5278e48d467e82a115ce2bbc57189e715a62bc417890630efa4f4a09ec23d001a341c06780390db61b94333833908d6101409e8d1a8673190c69492370aae17f485d413d96fe345a062c5a70ea50036326829319fe34a41488cfd1a0e179465e872301e60c541c48339192e1a6409e80c50186342c129825b066233e4692800d108a346a006cd2919fe155464b80390db60d1437283c7001a345c8948667076e25ba006c4cb19f201cc6478389068a145404f84291a1e103466f8fd710f21fa47f5868f0ef61e8c3c98737107e21b47468265001a45e2391c40704b6349234cc253007233e46948ceb0aae1cdc3e7900c8c9b033c11e8d0719ae325c9258cff0282096c6928407114234a22f2c091019d173e37f8f5a8b43194493f45798096168432785788b430eec12f4579a0e225522b1c0730eed149e2ab887e85ff0ee405a426788021932023c5530c0200cc29e895326c21a6434887c50f9e1f1c3a78046816b00ec29e407786d61f1c38887cb109618642938e42808f206446d81ff0f124abc0b8929f0c020354110803b06a6223405a82ff0b4e1d9402385cf0ac615e2023c04700ee1c2a05ac625067e045c06a822100760d4c3d487ad0f4e1e6443581e310624a1c8ba80b50ac617b42d082670bc91c5e0b891d521ea1c8c440943d008e078a370c5630b42404a326c5a500ea405c89f9446811711442524069a4aa1f3c39687c50ed20ee42b3804b048e4a0c70e91cb011601a2007c09300be003a30bc6e10c2d186e08c8b988b9f519443991748b53080c936456d8d46154c4554569886614a42e7453d8e2e0d7a1ecc54f07b1121e2a8860107b31a941ec44498aa20f62219c5530c3642d443e43d98c3642d443d41b38b0617d2078c5db04dd02ae2b283af0b19020e7f18fdb0026005483040819dee0ff47878ef707f23b746d18ef7080237c443b803f0b7e02049df8083038a0de41e092031e123bac087855d0cd228cc0558fc1230613dc1999278815741ec9088f0081033bdc72e84011be202045638eea810310046f888bb1e2e21dc298854b08663c04055860101023a9a055cf0912ba3c5c22482cd0762013401985a506ae121c32680811d4e088406a8891111a1d1c3a687d10eca1c2c431856d0ad20f6430d83850d2214f2040cf0912ba112488b8f17007e16fc078844325ae2c8c014828d01023b3405586a3110606cc55e44879e12287c22184470b52121a50fcea70c320354912444982ce19a45198aba886700cc06b837b1e1225744a3844908661c948b648bb88023ebc6f845b5879632b22b7c5b50add1a262a88cf68cff00d454643ff91760ffa077c48f01dd18e631c93548a8f151c50f46078e0a19fa142c2cd023902f605e93e68303060414240ed8d121424303408981da02222ddc3570b7525460db808312a100362a9800c88b704245f442f785ee116a531d01f217d288e53e8d3c8ea715546bc42d385a61d4a49cd21d12710c2e18586c2943f14e456246bb9fe244ba345c1890d164d8a33fc67f0d75235e174833316251d563398a2287ab02c40b983d50342)) (q (ReplayFast.packedGroup 6 0x5e608481ed042606cc24c851d091e05ec0be817f10fe05841668351073614fc1a381b3093200447ee80e304260424442817903610e6e0d984990a3a123c0bd817d02fe21fc1cd8419021207b41098161059a00447ee8351003e11cc2a485d50dd606c44428346836304240d8829a88e7106408481ed042606cc28e848f02f605f40bf8161093614c439f82e110d90d1e24c848f09360d1a238cc0118f216b462d439f8ede4ca4948437d8426007c8488932869708349e543479862304c5f18c39186e28a423986ce856b372415a83b5132d0ad615a83b1075e371215acdbf1ef106ce08482e702cd058e48d84248297141c1cf402b93fa058c5338207005624840a582cd16920b3c59d863516d61bfc0d985830b22165c15a8b6f0ef2238436d846b0bae4a742fc8b6910b222343e093d0856b06cc2c18b6b13fa2d240b18a67029600ac1678b3b07122d0c3ab87bd10a60ad42fa41b38056058c533814b16920b3c59d8ca116de0e245a1831903650ad62e48b54836700ac0a5816314ce2d241678b3b0c6a0b3433286690e0e11ac9bc8b6882972d244fe816314ce081c015814b068e1eec3df87b90ea21d0443081b30e0e0d2c5a9806702a62d9424680c716aa027456e817b09ce2dbc5b3890b16d506ce0b18a6716d206cc15a8b648367058c53389fd16d225b45a98207029600ac490863309222dac0d98b6f0e063eac94686990b061f3215ac471225906ce3988b54829706cc3df87410f761d444fe816314ce081c5b582b516d222341a58b5300ce032c53481df0122052c079819715ba08548ce434b856a2da45b5842116be15a44fe42b596d606cc3df882313fa058c533820712da431c5a984cb0b0e4eec5b7892516a906ce0b18a671c622daa0b1c02b05da2dac4fe802b169208340b18b690e0e4f5c24d84cb03662b740b2817b09ce22345aa8b6f16ce172408341b38056126c5a48921056a2dbc13b81b2856b1fbc4fe41b391ae5094318801882c700ac4fe8b491242058c9f493791042214c465816515ba44145b7870311ae16fc2e985d10366272a0b1cb4900560ad45a9846d16ca18cc095846b284a2dbc8828add0212058a15acb4900560bb42c38b6b13fa248446b910716de1fbc56e402b96922dac0158b6d13fa161c1a5837d14ce0ad45b485dd16be150c108888708de132c5aa8b6509b245c42758b6e8bbb27f45b5834b06fa299c5a485430ad316b45aa454392420b3488342b586fa299c1a589fd169208345b5802b093205ec5b78b550b92150c5af80b10bb20ad43b3925f059a0c54048856886fb2d545b68b6b16920b544fe8139103e2da41be802a86972d245b589fd0cb20d2c09c85dd16d2207e13a82108bbb19645b58b4913fa00ac5aa837d8b5a0df21a5ca6716d619640158b6d0dee0b9c5a489fd15ba0d2c2ee8b6f0fdf1fe45aa45dd8b0e17741968b688bbb27f43b787bf1046431c26d8b5486972d2456e8b4327521fbc5b7834b16d217745aa434ba3a60d2c84447ef93fa1dbc3df8759034a2d521a5c0f309960d2a32ccadd0056161c5a48b6d13fa0b3416a82d114ce2cec44e85ab16d244145b783330bca4ea486a84cb0d85179698583091c79150e210802a86fb10845af402b96da27f45a9865916be02c40158a670bca2daa015c02b16da2d4c5b484790a8500ae32c8b6d16a62d7c5b5802b06fa0b347e08b648cb32db45a9865908fe299c2398b6508f22da45aa80ef13fa2d245b585891f820b343b787bd10a617d411e808081df04ac10b8413082e03bc0fd465996a62db43f78b690a872dac2c489fd0df246dc41387c11042214c40f886b16924f8c9bc86590bea150c53383150b7e1a8c59d8b6f24f238f4465c9bd275122365a48b4327520c640bd8b6e8fdf2dac5a489fd16a62db437b892114061b3c53382cd05a2085c59d81291f824d7c3b98add0216040c48d89690fde08c409888cb073609c413f8291111a2d0c4f280f716dd1fbe0b6810b124203cc56e89fd030a061c9d48b670fde13545aa493f859e2e2249ecfb3156d173e07890450b9d24ee295804d250924de4f08a48926b295c4a149319bea0664789492f935a297a015cb4916d62d7c01589fc922337c44e18ecc801b00345c5490f801a31fa483c00d1d1507f600681fc920b003457a48e9801a253a0eec00d03b9235600688d488b3003422c455d801a1572074c00d01d1030600680c0899f003426748c1801a3d4a22dc00d08b522f600691ac82a300340a841b5801a06d22e3c00d0b8d22ee00689f09157003451148a1801a28222f5c00d0bd522460069130911b0034498487f801a41e2439c00d213521b6006910290c7003469e45b7801a16da0d8c00d036116ce00685b28a0b00342824837801a3cd2418c00d13351ace00686b28d6f003435b47e9801a268a25bc00d096d1ea600689588f4f00344b14507801a141a2bbc00d0aed1e8e00689488f27003449f477d801a24f23a6c00d12751c9e0068936882300342084725801a24d2391c00d125d1c4e00689108dd7003448746e5801a241a36dc00d11791a6600686ea83f700340fd43619206305c5ec8b8706c22a7a333c00d03563d3c0db85068c9b01342584641801a253c1284627840e446a2f2c5d9120916b610685d9016227cc3b74569821228fa0a0c1411c9d14be138870e88cf) (ReplayFast.packedGroup 6 0x2c42040cff72411002691685190d3100160048cbf000a21dc04080050fce00fc6958fdd078234640a280ab01dd0516678838519c502ae68684fd09f2050c1d884830289020600287e701021f449df83a7078202aca0a8cb48157001404087d1277e0f041d387e7028a02ac6a6414589fe13f49ff40aba41e3432040c8350102001401f8fdb0a964efc1e087e71a563484686864f015503be65a83851949020600290c51a31001664c80811a1200d40028d2b1a3a349c2ab840308d21382040cd0901de0514040809f807a07144828bbc81030514077808103c2027c1d68c98813f027c68641e1873a344411d81e0810314540028d2b09fa13e411d905b01020d441e2809f182a309c1da845107f23592040cd2b0476416c28a8081068e0034674434792a60d1c1c187c4810308ec28a808087071f4421f4081800a34ac27c83ab183e30d41e780811add0d4628a80051a8a35441a381e11a8505160778d2b028a32bc01a835119da0ebc1c1905b12a6356c3e284b30fa241241cd84131a8d0e0e1d383ad0772351c1c58d6886a332bc01a80051ad6078489c8d54847700d401d8c94828b34ac077835108620e0c6539139192a00ec0a28cb504760e9c1d48ca50717104c4e884bb0846146c283423b9a5600ec0a28cb509fa13e44a9905b0f8a1f2c65587d1101612cc24090490ca6104c64f8ca5071608ec64d43839a5600d495683b707061f1482d87d107360f8c2398ce516f233a2239d139270510c66958005193200d41db838303c2416c67a43519a5604e464c84fd09f20d4495643e39a8644e467143af800a35ac6768d55007607821c1c4fd09f24ab40a18351876e3a7a1a3c4fb09f212cc63441e186a21f7c7cd40ef997e002669584f900120e742a983830072101ca02900d068e1f2c40b84b7075e354c6af81e11ab613e40778c34875f0e0c695839d080e0f8c1d78553068e34421f1c0390aa6101c80687cb102e12dc68e43af89f612cc619438387c634241d783831a2234741ce80051a5613e43508409096e205c421925719f60e0461d860718690ebe1f18d111a120f8c1ce80091a560ddc21884fd23ee013c6b083af195510c63eb87fb102e10c425b853e81df13fc27e8c31182630ac20980ef285e25ca1f1cd2b073a0024684840109fe025c3f2881709c213e41f181e11a390f8e2008d190ab6304c69083bb19310e2e27f84fd07150ebe8f28d44873b0014693438589fa13e41d7864f12fe483a004c00500120e146a08039090a35441d380051a560d7c3e287d109850e161d380051a560f041e683cb1aa235bc2b18d6a80130e9c69584ff09fa13e400483c1079a0f2c68c83e3070a193c240880510121f447f58815241e025c25b8472870b13fc27e8d4d196a01341c287d70faa205c3f18097073a12de20484e087c713fc27e84b70fae138c1f18d4c89c713f427c864f241e1204a018d44896f13f427c87fb101610c4240864f1ac111ce6a180831a950e7668e838381063442004cd0909c60f1c6958553074e13ec27c803908e6101c1ce88a30f96205c0048d43096e13842108d4b0966310a004c3a700720e743e488410f8a1f4469585531146101c23984ff09fa0e141c1839b0012149465389e91f2222240c6868f196612dc210948289c734ac2a983a709fe13ec27e84f909d634fc01c8473090a101c1ce88a31a9a1f143e48d570fa221041c18525111235b425984e3096d13ae1d38d2b1a1200e4242839d09d60514a0687c48ac7483c2a7864f0a871f4441a80aa8a7f344468e80831a2913ae2428473074e34ac01c800509d60eac6a844eb8aae228c01c8407073a1f143e587d1102e483c6a184eb09c2352a275c4fb09f212cc28a8c4289c7108462144c3873632e225bc4ff1855121623983a71a56155c4518039000a13fc27d83c7078a0d7c25b87cb1ade355c40b840709c2104c2428d6c896f34ac2ab88a30072001427f84fb06be05143e58d6b1aaa205c20384e10826359c242c4b3185911ce1d38d2b0072416c0028d65073a1f143e8843f1a8a0f1c1e28d61028a356a21fc39b19550f8e1c2804d19690ed627e84f920b6502c613414589fa13e40a2434787f60d1ca0340778aae01da1d5c3ab06be40649074145876a25f41af4005a82234ac2c3843f21da096c12b858709fa13e46848cfb1a0a155c65680e31a323404329800519b2051424083b71931051640288071fd61fd442e83e3086218646888d150bfa44ea002c4fd09f2065c0a28485101a001221fc58704ba34ac8768d1d04b6095c21f8d05033a504221fc43f1a76330c6968557080a158a21fc4fb09f21a9427188170f9632fc3cf8d08883b1234383864887b700e41cec55524f50e6e27f84fd009a0eb41c2435187f20f6a1a3cfeb0f8a42c2195c48f20d6460c10b8707096e4f5a0a6c0670c4e44540a6424d8b0e093413041ef9ae6365c2038da480930c14024806080af015c11880e883973abc2038ebc83634b04770417fa45e10fa0a5c1b30a2a4f3c12c8109014e02a400f814b03661cd428a82130396269447793d500b905e63a68891083a10920a5c1b30a2a06cc24c848f042605e40f7841b029505e60d98499091e0d4428e810902f6084c0bc81fb1062141c0e581250832218c261832b10fd05e60d9851d0932123c0bd817d02fe05e41ce868d0e49))) (q (q (ReplayFast.packedGroup 6 0x4c01e804105b2166c330865f093607e42c8859709c63d3c166850b10e60b5c58c848d1562147c28a8239002a05e426b833f050e0a44818433f8cc2190c19f877d0901135e26b8c328a17235c1998618850f0a5c130904f0ade0a1c46142d989f20b6411c85910b2e166c1668dd304f6110c28592cf03ea198431a8017002607e4271841f0dbe18e446142d98c6a0b3416c8664829b2a3c50a8be517b2081c0578119029916865ee8a1317c2172437891e2893b17248f142d9808213e470f87070e061bb4166823f04660a7c2358643007a03cc00b80130022127421580ed0b0e0f142af8f4f071213dc16c858f062a44cc14b85571cd2221216cc60b05b21e8441c8f0f1b423c4c2d08ee88b1f4de41a687bf0f7a214c61a8fa10cfe163c599467f8eb224ac84f8a0a8b1f2cc43978ade89b3136456544f9859a005c27c88d711c217442e988ec89f3004400b80131e9e3d2c06782cd002a19a42c1859b084a10ac2e289130e0e471420e858f122a13e4431868309ea20440f2802b17262acc2448af713c22f8c582918f180119c65d68a81059e2dda31bc707137118b69a780188c3301143f942c78dba0a44163458f8e0e165c47b44e3882a138a0adc7b30641055e0ab815b03f515c63168d9700623792240cf131cf63a9476d88651dfd10fe6f280371ca10e66199858e85ff238438183330dba15c417241ff8c6a23aa07ac04b006a15441a9821d00ea0fec4f48fd124aa12c40ff80c30f8a1da43859283023603d40b7843e837306e43b240fd81aa03f20cac60100720d4c41680d505fe254c40c861911b61f140ca86ef02761e2424092ae870b0d5c09e412f95560e12016c12f005a246c1cc8e2f083d15ae37885c90ad516762ce92ac8af30eec2bc46218776255209ec0310a9a04f22cec7cf0e5a19fa2bbcb0710f50c160f381f51e8e241a022c04501561ae406d86b5050a09742e885d3060a32b447b90ed03fa2e9446f89d7013a2722182c5d30ba202ac02286b901b61ad44b78cad11ed011635c86b50d620c1402281fd047e4d3c47f82e4899f17d43a191cc860b1ad43588733122a2dfc2e2418f8b361cca055c5870aee063c26786b901b60c147ba842b0a2a097461180ab1585133e2c386b50d621c4c2ac84cf0b3915de35a86b1074e18842bb85590e4d15de2bb8515013515de31083a71d6e15dc8768f368aef10ac35886b90d6a15dc172851b0c6e1ad435888a08c6f117c31b816914ed188635c80db060a0e9c35a86b10ab21c4c267c42b0d72036c28a85c5099d184e2c1925a8373188433886130dde0e2c4344009884200220d6c1ad037207ea2cacc7717fa0b3496d82d5157219242ca8c71113a498411c909704fe2f2c138874902962ca4233829113ca1cd22cad2db18ee2ff416a8ab902520b3451b820d0df61c9463192fd0c7e374c5e5802b045202bc2ca4735a4f231e22cad35f16520c5c0b893d10b2a1edc36683b48e4b31dc2378bfd05aa2ae496d8129059a4d7c59487250e3a0c549bc472584fe2f2c18b93788e3b0b3414b47178842315a375c59b07ed07268238215286641240e443ef80764aea043c8251ec20fbc9d9808703f5152e3a1862688af2d6c5b989ff15c206945a244518df61bd464643c3813a463c234817117750e8e5a689fb16962d3c5a38ad7167e1bdc04e91ae874324d44978942836b3c641fe8efa809f0f0c87683a1036a3c0c1e1804e87430f0c22887fc836b1bac1e19117009e0e8420683710a5a3f7400883a308a23c1422b92cf0a9637ac1bb841b08323bc40da8eff0d423f5a0dac5150d6606d2375c3c306e214b47ee8011074611449df804f222e37ac7828e571d8e0ddc1338ef08db708748b946d386ee3bd2346c4b90a25198e6408443053519666be82c4867f38043c9433d867e0cec19e8b7489b3136455b46538fc214aa324c01f0a5a14dc50c45438a8650ea316c039006a35ca30cc60126c1069e0d38b18874b40041d2857b0cc504c611881308c2f0f942de415196020544227c2ed09360e4c21241518e0e0bb49eb849b0b8a113c44a947b02a22582227c421161e27bc58e8ad9004e2ba437f820d163618b4091861727a227843df844f0e820eec409461785da44cc24d821702ce042c47385dd92264e32227c7bb0f7e1ef4400874110a6113c40983b3115d15a63f489068ac71c1488545578b0e098229fcb5915b226145a345078fce21dc33444ff8d46185c3e144fd838a230481a82c089f722e43f544f98dba18cc46a44eb92e6304a271c69911f216da270cdd51cbe100472a44c394e23aba25fc8ab10c61e8c4bd8453097d015e0298056800f00f4072800726fd12ee10b8968833736d46e1819b1b1112de20c9340894f147c10c44859f8e4fa2241c0af172907de1f48426800b00140fb4069800a01a2023c005008d1206002871688e7001458b4469800a476217bc00505ed1186002901c889700148a2443f800a3d02218c0051fdd108e002946481a3001406843e3800a476a1dac00522dd0ec6002882a83c700140f143af800a1c721d5c0050eb90ea600286d2873b0014424439b800a20ba1c5c00510510e1617489be870705ec25343518fa21f1443d4021859e00821a3c4530d310cae2c3842a847718cc19541e1a3522b6c7fd414588c2112c23140ef805e2f8a055ca21013a) (ReplayFast.packedGroup 6 0x70c06d8109012203cc16682db0cce03bc15a83d114ee2a842328a2081bb071407181b70a42070c12a817b04ba08f436b91c3014e036c084803d01220b340b1842507824c1c14780b905820374843944f039a06d4327802b079228c430488b318ed0b2e057802a836b06d47894163807a10847ee40ef8386036c01e8667260d038e07182e902c6042425283cf038a070c251803d04aa147421080db09fa0f2c2af817b051e11ac0d580f3059a029c5c2894d05964ad45c68aa7172203ba232c2070056186c29a42cb9afa0b2a1e4cc3b08e228ea071d15d01c5058e0e180db035606dc01e891703f60f2408281628793122c08281b70356070c06d891703f600f41e4445d884e4ebc21544599afe45ac6e84457863a317a1f8c5650ace3c7a145c28b053502e61e880b907e111461aa854f250111066c1872287c30f2c0b3439589520f82171c6a1261104f61ab822101aa04f2116c22d1c79063e171818e82a3052c0a842c5821224a2099c1330729049e093816083bb1b740ee40eb81d60b1221fcb83087d10ee37f845087ab14c42a342e185c21922032c0651389034e51e842a80e301c406940c1a20203021d1c35516c5088e11184588307060c21d433f89aa0f520eec6d703b90c261998b20860311ac4a342e589f6293216cc03d12090b5e13f82c2858b117466393e0850f1cbc459884d0122410c88f8260845b18f42f242058aca31020fcc02b015e152c8ee41f389a62cb20f6cb1909ae30ea0edd0431325075e199934f0ef218f418440158ab600541e58668802b10ac7ee801506e214c48fb87070cca18d49df92f6834302bc06fc95f27d2160c06f881a82f302bc10686ff27a227843db858301bf410c06f823e829b176c39c87412086215c0a680f082ab166c2ab8a11047d05361148802802f010401e8a1b002d03fe10682071531005e0a68017002600447a581bd01fe0a0c0bc40ff859a03fc11c8dd30022005c0098f4b02aa053407981a1052e160c2ca8333062a033c0eb81db05aa27844ea8a490ff229b20edc333019e0e8c16b8b0483af033c0eb83a305ae2c2a0ebc3c30f7e1d644f08456834308e416682c50c3e033c899871d06662e345f183c30f6e07e46278b5b18a62f142ed83e282f3005416680ff0472374c83b8011002e004c7a581550b060534020803d01e609c41488179059207b40fa81db03422fac61f8c4f08822ab20d0c03d029a03fc008801700263d2c0aa81db226607cc13082411632033c0d090dd0f6e1e940eb8bc505aa2a0a0f9c5870d81076e020803d002607cc2c38a7703b507ce020803d002607ca0d0c041007a004c84381a12266076c0f9c261227a32749a185b9289607cc44286990a32109a0edc58703fa1564a2584a50baa133463241a1a10e010401e80130342161c2528ec8834309841208c9d0b7213243d88be7163228545d78b4702e619e41804179819e160c36b86dd0c7a0b940bc824104ae32740d081db074608143d88be2840b143462a908083b7033c0ed836d05aa2bf20edc7b121ba2c643db8a2920861e9483181d71681068657d87b116322f8c62889e51785055619280ff0472160c0a6803d02aa042c16680cf103a275c0df80cd117e02bc06487390e82410c42b90630bea064e120889882f309842ab926082ab03fc11c814d059a005c00980111e96207446f40ff821603fc0a6820481ff042c07f82cd047e05e41198041007a005c0aa862d0abe0984166934f21164ac20aac0ff02f20b3411f8229029a010401e8a1b059a529c06780f302aa4204286836d15f61bdc16a83a30326176c8f188330b921e145dd8b0d0eb205c40d0415582aa064c1438f55080a384a0c9cb0509be30020aac0cf01e605541d1819303b62c344f584d10939076e1168c11143a02744c74193981e08b458440ff82f20b3411f8229029a010401e80f3002e004c008831504b60ccc7a58f4f064a0a4406790010326081407f82d902ab0cfc1e187bf0f6e1d6482181550346427c04e81db13f203c450643c3869a4374228433f861e2cb437a834d0f721ef44308853223a1cbc56a430f966a0b5452e42d9819e0e8c16b8b0d13d62c2c58480af0dde196a16bc22d153a303c6018a1d02320f0a116cbfd0ad6463c50340ff819e08a426584650f56256c1e9822d050e0e8c2d080ff08422ec45818bf50ad62fca143c2871656195416a8a4913a6297424e8a60850f137c63d82d5157908165f18c3903f30b54553419389ee128c4db89d918963df48468be282f3053400b801300223d2c0de414d859a004416c814d047e08d4318817903261c1c3324179802208fc0bc82348327010416682d9029a13e40fc8011047e08d42b085390a6e14b4999803d002e005400985d51e963d3c076828704a62d5c16b842b09220c3c1f982f5110a11f46f78b1911262ac481080ad063a064c1028a8f16fa108c41342d79d9610ac3ce8491061d0a1e0798261062a0c946db86ed271e11ac321858f0c1610ac1d3849120ee3c3c2c688351e263c4477f88d31d2107e6008823f046a010401e8179143613da0bcc63100c105362cd842b09f2197c330859b0b2e16442c182d908d60b34020803d01e6005c00a80130022126c24681f90a2a138c7a7850b019e21cc16b8179131217ec25f91330bae14fc0a689e1156505e627c8011002e)) (q (ReplayFast.packedGroup 6 0x59c0848b05055e00aa109c02517fa14240f28bdb00ce2a4c0998b0503f230048c7802a83f308f47e08bf7047207945ed8bfd03f2126c28a8bff042621bc42993d30055084e45384bf05c21d243e9909483f314240998b050402009404e821702d225940888bf902e611a401541e5804a2ff42c183cf08422fc42ec80b103ca05ec582809d0402032439c87ed081e38341e98bf91c4a25920f2c0b117fa17640128c0105421bc42f88fd307ea2fe442b8b0509ce1fc436a90e883b7257c01541d5874e2ff4215817b18020a8437881f881bb0e9c215806701ba0b2c31340dd8ab600945fe81390b061cf439c87410fba203c42b85f5054205ec58280dd099613945fc81730336219c25783f91b820ef423a847f06f62fdc5ff842d285d066e36386cd0bf103760bd8b050e0a16fc012852101ba079412a8259177a46f43b5819b17662fe41fc840321e1031e39e8851018e17d404885bf01b90546638896d1841041e0d48bd70956041a0a7c64f0c41003e2b3800e81770c9c140409581760adc04a40bb803e3dd404d833720a9026e33e867b15f102567ba9024804b28a401580af186e00541668be30ede1edc82180f10f761e648c885db0dfe083417382e905b600945538c39171e051c387832505ee2f02012cbe3002a0b34514820d05d230e493687bb0f321edc3df86fb05b62e3c1738aa7067602ec1ef401580562f8c00a8a29041a30dc9c087bd10a6176c37f85f91452005461b85db17c608349c087b72086184c4194015802a2a9c5f18025012a1efc3db87bd10461d04821885317c6026c61a8701145202bc61b81510bb64fa4a5a80f1102647742fc8b19013215345bd409b8136304c44e87ff0842113a04aca29041a437461b40258136304c00a8aa717c6261c18a8163163244cc18e8c3b061208b43ff401597c6026c60985870412025461a87010056005482187b7069a4f8c1a78c39059e2e3c1cc84c8802b2f8c04a81390136304c012822920be30ac0a7846b109e0f7c1c6859b002a0f420a7cbe3012a30d48968be3012a026c609858705aa0b3c61c81d5171d00965f180950272026c6098587004a2e3c6e9884f029e0b5461c81d587320e248fd8e86829f04e404a8dd3109e36ba012c095186a0b3c80f912d012a30d409c809b182611ac42783df0c6630dc2cd8bb518760094514409584120cec04d8c13186e1bfc04a846b029e2e3c1678117069e1eec3df87b70f32410c05d859b0e0e252c8368a29186246d48be82710056176c057906303b6078a05dd0430fe2045c04d8c13186e30e423b86250e1e46ac2108c2b0bb20e2c33780bb03aa4a4451440bb84e202ec7d18d3103b7090417b816d06262f020a7c09508d6082409c809b18261bac61c944f05aa49b42108dd30f6e30ac0ed802a812b026c6098209042630e416a8eb724da122c3dd87b718621d443d28119029e03cc04a8b8f053a49a484e829906662c645e0827122ae30ea04ac799012a1c3a109c09b1826166c24b83f71d6e0b3c5c741518136304c162810904261dcc3ff409b82a230dc61c858917c628a4106809b059a0d6c2ed802a813700ac04d83a702a21b040a58b19186e30e42c48be3145208342ed849d13c20d6c61d913303ae1ffa0a8cc3714522f8c04d8987099a0bb40a8849b04ee00ac24e8c3b0666235c17f8048899b0ba45538be31452019c61b86ff099a2c6401581f9205612742df8583209a30ea266ca2900ce30dc5f186ff0136261c0bd8c3b099a452c5c783a317821d5c3df8741102600aa266c2e91452019c5f1809b186e11d461884b50b0640ac01544c9871247ea0bac175005512ee138829689530214046841e8927360c35b43a1974a0e8475b430d8212059a0fec58703f90b7e05480a705bd06f65fd8ab705aa31ca06fc1bd167a007c166910701be0c3425492da81bf2ffc0de8b3d003e0b34883830d25b6124c42f91211042214c166802b015e176c06f86571fa5124e59e92db17fe1be41668333005612ec05785db01be02447c386570aae124c2fc44bb967a00ac05782cd097512fe59e802b015e0b343ff84bf1836132425dd2db0dfa12ea264c1bd167a007c166809d220e0c3225fc7ff25b606f459e814b061a0274100802b015e0b34064814d0dee1bfc5ff44a9a20a217c19984a9012200ac37f80af09770534a5a44a98dfe083401580af02f204c40a68821296a0674288449d863a05e224ac52d2191124ea11884c885f410c217826c89030c944ce447197be0c7458a446582e219d4230445983f61b94592430f861e2c221a3cf5f068d07ce9b581f2889b26dc75b44358ae649821e4c49308850e8e193827f263e3ed450742c1847a1d8a140cf8b01b62512055c6bd01561afa0e1c703092906d66c18fe9097506a687581a921c5064e419916704d9061605883af030a176494885f91ff211341d141858bfe154c4bc900f0bc220fc1c587f50c5610d20b1c109123d04ce0a58bfa8263176c3c1885320c6064c9b940ef864a09fc84e9351026200f40c294570501038e4c1838081bb1db422c40db846e029c0e180db0cce0ba406e80a701c6070c0e2803d059a03bc88b877f084e036c08480f3020a3d3c48d813304fa26dc0888f070c1610ec017912d09b22a9a077c0dd01c6170c21540dd81ba038c0e2823d036e148436b91c3014e) (ReplayFast.packedGroup 6 0x45c63b80df0f7e208c05582cb012502ae638846f0335024e08b8c7701be1eec3cc87bf00c2318c055833b146e0374594820101264e94610889d173e048c8be81e304e205c40b98bcb1af631aa049c11718ee1bec06f87bb10d6018463186230cba160c3cc80ab01ba2ca41738093024231e48be83330975045e055806118c60bb407d8c2101b2165c2c8811718e2085c24d849306e228aa08bc46d225903ee176819e815703ec63b82e901f631dc00f81170e060ccc04d80aa822f037407d8c77157201846318b29146e31e40e987bb0ea2054c0cf8c2081f72ae419d80dd1652037c3dd87bf0f3203ec0aa811b18f1018619d80dd1652046455c806118ee037c3dd87bf0f32045c07d811a822f018463b80df0f761e643df811915720cec63c815501f728dc06e8b29040203ec16d811682ab2ae451b80dd1652080407d833302aa045e5cf8117023e078a030c1190c6605d463c8703031e0ba4030833311ae1644022830a831f18cc2cd93ea82eb0ba4347818f083a31c208cc0dd16520464176947b0c6610b40958c79031e0ac46388c6b02a3233c11d412b85da070a08cca3701ba2ca41008c770df6037c3df88230232085c0958c70823331dc06f87bf023231dc37d882318e228dc06e8b29040204ae28884db00490466247812b05ce05a206fc0dd0b522ca206ec15117fa28dc06e8c2100ce037c638847b02e9037e5fe80dd184228dc03380df18f21bd400f81a3034a318c23a811903aa0e8c5e58319026644220eac0dd184211d45fe8a3701be31e437a914b173d06960d182e90839068e5fe80dd184228dc5018c7681bf0374610817b012a31c463b847917fa44b49bc82cd01be0c540aa40dd81ba054655c814b02a231c20cfc59b01b10376015815118e205ec0128bfd18f21bd451b8207015e0cc406e834b069e02443df903d0fe231ac89b871682a300945fe80dd225a1a540a88c788337227c638418f98f21a54012415188d614240c78ab9050a373c97081510b3624620c7c10908d6509c4418c7708de318a0bbc2b7015505565fe802b0682007c51b820d015e066c55c818f18ee0b5493687bf023a2ca40bb815503c5063e381812f031e026c02286be83370b845fe82dd003e08b43168bcb11ae04a40b18b29062e3ab20bbc16d02e24bb45e5415598ee0b5410481df03b204646318dd325fa18fc114802b17960c5c7b187b720860ed4366826e823f0b2c51b4093946e074c08d8ab90596024a08dc7bb0f321efc18e8a37041a0cec07d811b173e0b2c0f1811918c64bf431f819b1795046e3db820d0676045c16583ae81f705c40b98bcb18d60c94493942d0a5e2e7a049c1d30f761e6437d8121012607640b88173254e2f2c63582711af5024e37d812103a61efc3ac831d146e083419d81e3023e046c0918c630126067c8d980f312c231c2049c139135626bc04c80930e2a1d2c07d81a309ba07ac2478c70823f045408f8ab9024304845cf40d9946e00ac0578341003e01245fe8c79041a03640aa86f517960d3c18c81a502ee1efc5cf8ab91d5a0cc459489e502e209c40f181230556318c73788a91129055606c801f009231e4192815516520c74756415587122e7c19280d9146e083400f804918f21bd41a787b720861eec3cc8751005602bc0b28ab903aa30840ed8c5702aa318c92d91b482ab0e347c2891702a907561d3815302a212d46314177841a007c0248c790dea0d3c3db833b063206945cf811702ee0eba0d2c6750632083437a834f0f6e18d41da817782e22ca41988eac81b328dc01580af041a007c16680dd02522ca40248c79063a03648758ab30f6e18d41c48bcb0cea05c41da4049a09a0ccc02440d9946e00ac05782cd025203645cf8177179608fc87587b7208600ac5cf8229243a09a444a824118c61a2c091866d18d5036651b829f23821ccc06c802a8253037459482cd18ee165496d82d505a21bec55c8121825228dc01581e518f2036484b82d704e2075206ccc7921d61edc82187bf0e821d6418e80af041a0cec4d589af045209a413782410d9a177c1098325179627940b881a504860ed40f1863f01b2318c0909123013250f438a883f0f1e09e494485230b9a1aaa109cc7921d61efc3ac8c87179607e60d2802483cb02bc98582e1041a007c199822d00322f2c18b817127a21efc3db8759208608fc114826904de09043668261076a02448a084cb2249076e92d905e83ab27945e5413382660b2c0ea4133859a04a49af8133165107561668ab315720b5463b863501ba0e245948bcb02e20c5c0cd8c7906664d3c19c419b841a19d43ab83b50f6d05de87587b704060cec4f2817105460eba099c3890c6a47048528bcb047209c44f2806118f103765fe8331003e0b3406e8163156503761988a37005602bc06e8bcb041a007c166816315720a1416a8c7918ee04cc3ab86750c6a1edc8e783b505be05dc635903d18e21cc401240dd86620372099c315063a0c645948bcb01bb03740848165213a4b6a06ec2cd294e2aca063ca1717fa160c01281db0a12084c0638a9302662c1426781f90541031e0ed81e517b6084c2ad802517fa160c0ea80dd160a11ac28a91cd099e031c39c87410b7e0a843ee880f10ae181c1df819b17f20fe4201886683b700945fe858308562fec1e7859b05024cb40ed4281847a)))) (q (q (q (ReplayFast.packedGroup 6 0x3f0493381fd23c2271c0b884f5017a0f9c36f828482e3052c1958fc123c2085c08588e7036a05c419988fa82e3499c7168e1909521acc130416f9fd23f0410b870702de19a42e291c50c5e109420f83e9047505be24985730af619aa089c5910c6219aa031c5db015e0d0410792e9060243844af83131036209c02f80632086418c41985a700e6044c438816f0ced044e21183af2506044c3b8416f815e05c40b78192869b175c1374015822e0052195c0110036440410b88e681370ba43818b1301360cac2c386bf083a01142278217093619a42e2815504ee08ec24985af09790b7637f82dc867f2a444ed8aa7067e2a521a4ca99152e276c53288d911ba29fc37e86290a21011e01d8046867701f49ce433993320b4217dc32505f50cde15b826081df0b6c077403b8076149a19ac58711e5007e19b801e830b1b8c0c242d982120b62194caa30669062e0c58ea8864f161c814431d8a12120a043c5af010d01c62a686e080d300d40344037806e01c218cc55311e10aa61d9893a854f172454c40b186820a9c15480b086271214a59430b99160b92022c2b70089090e12184be861312fc75b4301939a4fa217fd379142d0b4603e8ec082430b4409042fb9eae12240fc42ed868202bc1d542eb94d6277a16fc38f0b010b762ed809880f72eac03d42d787ca109a0b1cfe51f21007e00f8162821f007c087409b803e026a16ac01f08b103be00f80ee805b007c01642cf803e1962165c01f17410b1600f8f4e8577007c34242b1803e1ba2152c01f1e95019600f80648547007c703429f803e3812145c01f07d90a1600f90648503007c48d4279803e116a139c01f130109a600f850484a3007c6be4243803e38a200cc01f003108ee00f88fc845f007c47c4187803e061a116c01f1191084e00f88c28413007c423412d803e04b20fcc01f0a9107ce0a18d7283db080c1e141e58bce185a0efc03d2721076e36a83dc80ff21f43e28407007215441a9821f0f2e22dc2c2807e83b30d4c82083da83ab1304819416382c604720e2c54d1d9d06e61288023265e0a2a0bfc2fb053901fe2f6807e82af08741c2407f8b8206e203ec07d05763b3a03ec07d277e156c0ec407d879a0f04761807d10763b340ea8ec91b2a2ee4768407d80fe07541e683c11d8601f46f18ecd1d9236543ec871b23ca50ec2238ec701063b140bf8401072901fe03e8de31d961024012407d879a3b342a685bf03aa3b2401f83c11d8601f476580251da22b2436183fd0d4231ec76285070da2074c1be8f7703924f7c825407d83aa2b247668ec91b2a01f47278033112d01f61bc81d515923b447668ec91b2a07148018bbd00fe01f40ab8ead04e6150c223907b1d8d07667688ecd03aa3b246ca8e4f053a15e411b8e7083ab075443b8de283ab0f2c862879b1d9e32b40488ecb039e41fc11741c9884207220e9c0db0a8101d603a80d722c618520e5c1431c9d071e3a985250e3d070e00f8428835302bc1ce84610f0e0a9441941a58eaa289a0d1c5650ace3c6a0cfc8a92151066e251844c831f0adc11f418b856e096c14b41138226045438c41858dae114c43140039faa000a0bbc039137505d61ed88751ae905967888def080e3b6a0aac5910cd1054e9138f1882a32b04641861c82672a8449f8bda825f3c446f984051dbd04ae31a91c482531b2c1808f08821f05640ae88e900ae2312070c10f1902038425141238b721a62090c3490f7621ac24f411f88023bea08dcef51e2210046f74119876e3ada08bceaf1d7210146f0410788860a5a07dd2b10049037e0e58de081bb4ac455340b183c61e1407840ab8662098204cc0af11620d2c21787b6812b07cc0f640938162176481d90e680f70fbc72840498fd2040c0c540218092008404a82c5012500860108bc9004e2fec51a8c7501ba1d5a030c5c9004901265fd8a3500422f24593802721be012463a87bf0eb207e2024cbfb004e00845e48a35164e437c3df875902e24304381802523a2132c9d583330e550086010804900c231d434083290b0e26a2030ca3517f6009c59390eb0f7a214c3dc88610f6e410c3df87f10f6a1d043ac87f9063a1a3c17786ff041a0cec4d3832500c21a2c63482f509e205cc0d48bd70f1a041c0e386731e4a151403d80d70132061443c4049809204e45fd8027015631d406f80dd81ba009206fc1391c620e2449e40dd8f7a214c397802a81570c9c14287030d0205dc4d4409385d20472030c24120c600aa024c021004e00ac55b8bfb0dfe05945938a35064a0bac1848c75214243ac87e87bd012204c2010c02717f61bfc51a801f183e00ac05782e9064a0e245ce8021156e0594593849d18ea1c0c340812f009212043898018804f2ff406e8b2900c20b340948093004e318c0958c790d5a04ac63c947b085a18cc06e8b2910461ed45eb8c6b02a20374594912118e1024e0308129146e04cc559402780c204a451b802718e21c0404987bf104602ac07d8c20815711b48db409380c204a416680dd165228dc00f93d121d60c5c63c8bcb11ae01242e8848111f9009e0308129067628dc06e8b290402009c24d8b9f0246047c13b809303c61efc05540d98b2e19a2055c06102520b3406e8b2901b243ac17f8c788127018409482cd01ba2ca400f816d02e22f2c24488fd01b1018651b806118c6) (ReplayFast.packedGroup 6 0x2b444f28a8881ef172461240759cc23a046fa8efb1e0a0874025835700e903861528166816f02dc35086a71da102de76586a31e2500be880932f02be08fc265824108d602dc11a921d16ae15f407082ef09de00bc00b81a8816f057c903932f04aa095c97e82a3193a05fc05b802f154e005c70140b7a8a60062017c139240e057c11f9101265e095412b846b01e602dc376851704324e440bf8017005e4bf464e80f6805f08fc11484cb04aa095c1208139046a2d5c29b82ef084e00bc08885eb01ed02de05b823526662d5c2be8374816f4bf431f8122810b14540af8cad047e027c2ab81af03761ea4162808511d206b41258109023a02dc9a384a30e1204d449c8dac835b06bc0dd87a9092209e40c1c2bd052d02de0dd809f195a155c0d7815f047e1ea416288e9010a0234084811d021a04142768183020e128c13c81db016d060e111845516c1057e0af82e923de14540c1810d020a0ba4147815f056e027c25181ad0abe07a419484e9056e09841c08427071a079a0f4c2b709da0f54130842720660e3410981e78502107a0f0c971087612e460441ad830604341b94183a3fe00241bf823705d2057c25182b711f618ec147809f09de0f540c181ad218a157a0d6d08b066d060e0af91ff001213bc01282e909460adc04f81831b1601049584123a686048a02ac5e905ba07745fd4015802a10aa00dc49b091a125c38382e9012e1c1c24b82e9035a1e44008801b003a440402c805503fe085448484b70efa0a5a0d6c0972202016402a81ac812f478445288d48103065c040809683bb0e449f441b99b9e4cb48c88274805f03b40d491c9005e30241698b80835303b44f1912d069105ee149828d1e2e39740238ea6828b377c0c58ea105c63a9208bc0090855039e0138bff14720e7c62c40659576019c51c404583ba1e9a011c55f03f100667fd89412351004e10084648013008c38280130012006402282930d7a19f4073817b265e078489e404585ce002600c80130a3605ec00493bf00821084060801300320024864852d0ab608fc9df85150a3622742204009808a0ccc011801900261394382817b001249e400a932f0b6d0116073802300321c140bd8045265e005444e83330c1a1af2022c0230032004c28a851b02f6400c022806501ef380c01240e780460cb2032c01706664e42022c2a10549008e00c80130b0e0054022401982f6004c272801900460ccc15b88e30e0a1af433d867d11f60a6c28d806504c2480c16d877c80cb06e49d88fbf057207ea011c2e700330ccc14e40098026090c93c800880270ccc361833301361c140bd82b7041617442e980f700320cbc19383f300461d84009910b0a42051453b932f03ce25dc14583a080271c1407b83330ba200641f9801312ea082c2128417065e43b415b809b02f6147c2b4811700ca12948ca84be80cb03dc00c8381066625d483783270ba6082c21282d90426174415b8705111e183413440198ba60ccc105842505b2084c07b82b701361c141708019083e01940f481f50a4206a425283350ec2039c96b829a835306a44b540198d021b74199820b084a0b6400c809b08360e5c11982c90a3e129448781a905350b26382833304160adc04d910b14ee0c22119c3330416109416c8019072e15fc15b809b0e0a43bc16484a526dd019617085d306660b6400c870500ca08cc3408333056e1832170c3330e0a1afa16cc3330e0a1d7a07bc33301ed05960b2840925a1069e1768858822f045c0d341a9a1120052058c5db015e0d0405881a8837f06fc4eb8333056a03341988ba5231e237a161c75b07390ad64da8a0126e10ac60bc8a9a854f0d8c06f84c3080644e475c410182020414165414b8aa6052a0a7c031009641cc0a742a18022006c47340038b4a167c0018f90848710547c084e5084d083e19082ef23e50826012802718b60a842d68a3a84071a8c76641e18aba140a0cac2090b7a07e20c9c2a71539063e09682c2807700ec0ca418585a23b843518ede82e70b4476390931c9d05c695a802482df524c16541699ae610046cd414b83321a844e740eba5b236941d983bb1dda013c78540bd8826256c0f083c7078a42aca3c83a4807300e46f040498bce16f200ac2e7017a145405e849b0092512c00a855924c2491c93392390e0a1afc17086811b59005605e8049002a0b6424d821701d6126c25f40eb82b203aca2594a70c820982075c2910472425a024c0bd05b2042c02480eb052e0984087823e81d705a405e849b002a012425f930b029612fca53818f046600642998025184a2c4426f8eca809302f424d801501d63f040a5825b277e157c14881030216090c25f9097064a1e44212828105621a0c1f4804882d34efc9728fc10e4103ae05e8fc10936110c0818185188e12fc00ac0bd05b24efc00a40bd82164efc7e0821702963fa40b48d83036a239c0b793d70ac6442c21286d50db212fc75b933b017a131404a8db31e7a0edc0138025184a2c443fc8a20817b1d3407580bc82df085c08588e702de132c0da8d8302d24efc7e080f30296146421281710326259410782b5097e00946118bdb1622288460e85a9040602740b988e4841f12dc41b845f0d661a043064193884a05c410b810b11ce052c1958fc109ea1c840da80bd266608fa0b8c2170216239c0b7814b0656)) (q (ReplayFast.packedGroup 6 0x2ac12080e913c63eb44ef802b074e065473c8f091e16367c9c581dd0b1506e63bf92952561065605582410366277c07481698372278a074c33103822bb410a80e90535056e1688ecf080e378a075c0092341020601389ed05ba2bfa009c9df015e0d0452f8109159a29ec5688a9b1512173c2ed86f1055a0aac009405181020b9c01582db05d208dc166805104b20954075842b001200940a98e791e123c2c6cf8e59271608742b3804b01ee00cc172829b048a3c320a9c15112ba054c12b8da481d7480c04882db05d2033c166815b0012088a028c08105ce0b6c17482cd00a2098412080eb04c200940b48f091e1637b40ca822a82d325740a98da502d2065607b92130d95054e1dd814301ee397a075c02b13be2a9c132820b001202740698de280a3020417382e9046e0c541468253032a08043798fad084a10340758e791e16367c72c8e8f1d463c3410e804b00e6169c06a860103e2014477984131dcd03ae379895d02a61b2c075847f0776369c6c78d8d1b22477c300856710b630f4172837702d226420a9c1531b4a090c0e5415392ba054c11681cb81ee30620cac20113be2a9c04e8a5114ba297c2c4811082c71a9c0b140e7a65a373c8c882ea81a70d044ef820b0c22102c48890d10bde176c8c89063153a29bc3c186970c4a0ea2040c0e705ce00ac11b82090102095490182db05d2109c0e5868f053649e447d90a70d320b7c01f855f07a224040ca838d0bfa226c76c8f091b3e1124786403fa40600fc36880d28397109c06782e905b6480c0ad8151074e072c785802503aa1b4477983fd03e713dc78341d592024b2a0e5c0cf03962a2c34584f305ea36820adc9df015e0244166822301923f1414d93bb24f223ec41087bd214e132c34c8a630dda29ca040c0e70aae090410482e7059a09940408ded03e63752040c0e7059a0b9c1048557048209940a88427081a0ba411b815b12ba020434781d51b4a36142a681971fae2c646cd84090702368425982131b4d07564ae840d074e050c72f8e470a9a3f5c72a890106ee394c897822d1cc21f4441a89548103086411b82cd0e1202020adc40d074e39e47848f0b1cb208ac2b3819712020ddc64e8ee705de013478687db0d46056a040c557048209940a88427081a3eb401580cf1516017c1269165071a0f440ea82051b4a36146cd8169010107560ea84152066105c113836f04d1099601589df154e278c10582af1c6e2a62105c9df149e464452e420981ce0b9c0158237059a082c12a820884c7033c1114209812200241d3802b05d2033c1668421044605441048da51b46367c12bcd8f0b4e09466d3864f0d4613fc52382dd182108260a8800905d20b340e58f0b00123c343518208848b3a3c2d386d1286a3bcc03683571a72259c77e41cb859a050c72381431cbe25741168e6121022c7c4aa86a305de20f46468a470f66072a0a8c1511d91088e4ef8aa7015e03247e287bd01662a741438a988417155c120800908421e2c1058ded1ae6378c6f982050816277c55391910325082e111822b02a208146d28d8502d2082a115cf0b1d9239647ca820b832e2c62102c14309c20092073c2e7005608dc129825901ce3eb414682010de60ccc18a83a706820944213820b081a095c122820512ba36946c28da71b22363c6c68d990b4e1b1430082210ace08ac21b4257884e0f04119c41301f50816102824484170ccc1468315074e094411983c1041509464ef8aa7013a293c530873114b5039e14682590402094c1d382e700560d0417482cd04a20f44210837b0446039c105c243051a0b34103822d02a6082c72c8f0d00fe3b62100c2011ae5094612c8fad04a60a341738237059a0e9c1e08421044608cc122895d040a369c6c88d8d0c022912122c6f31cf23c24785890d1dce3a8c7868e8f043a0d5430085a718810816379895d0286054c1058e4b1cc2394c10f85a70c020d5410242338466090e6d18d9f0c9e369a119c6f3045a39e47848f0b1cb23b9c7518f0d1d1e0d5430080d50b4e01cc36d422d92ba050c1a1422393be2a9c04e8a4f14ba16b452942139b0a40146ce420b9d1e3a5472492271d05081e78a817b1db9054e785818b02a6397a100cdd51bea377c6f892271bd907fe0da82171fb614b422040f7822e03dc01341fb83420bfa0afc23d02bd07d6300888a83d34abc132826305ed079e281829a83c70b9c5de4131826200aa030c02700c20822090cb1515ce048457f415582aa42f202fc05f155101368978387009a36a20e5cb2f0bb60a1c04c831e835f009c0d79191144228e44d985891d9906be4d08bda816710ec1a740a1815e02cc05041518396365202fc1510c8a0a1c55f401d80be1c1c00e8db682f328940bc8bde82ab009c4d082dd1365015602a802681cb085407280d902aa17144088707035e0bec3be41db93ae23d40d080cc835b2bec84081ad0a1906ee15f822c835b02bc06486f7029906a6840850d15f628141b6411584a2473a065c027172605e45ed405fa6ea1c1c31b877c800b02bc2ed83410de20c6c00280cb0e721cec82187a507c60ebc430826f022a06b2002c31b015e176c1a086f100be06a43c287ad1102001413781ad9fbe09120d4c75903c604ec3024135985e0f42091c20700ce4bfa08eca03184904460678a4f126e2972084ca9b14be) (ReplayFast.packedGroup 6 0x172c897859f012500a614d803310ee0f149c783a705b608dc6cb8e731da63b7477081a32726087412a8e890b4e480c213840d086e17f42ff8029088a3b5a034c0e90ae202cc03582e705b608dc01982cd00f20a3c0af80691e2a3b3c6d28f1903163b7c038c4871e2101a61e2938f074e0594061807106d21f2c42580d100d2377c6fa81f51bdd01a61d383690f92033c23580a300d1034674c8ed103ea3b2a038c1650d8639cc74d8ed31bca3b8416881851db60874300835508a2067403885a3161a2cdc59c8af308e627da061cf171dba3a9c45a8f0e80f300cc1e280e90ae24e3c059806b074e0b9c16d80cf046e11ac16680791e2a37cc7678da51cbe39fc8688f191dda3c8476f8f39118e01dc92280a18186034203cd38f019e00de075857104c200ac12080f7006e01a46b98ddd1baa37d49c9807906be04ec92287cf032211a2034c02b080e0f6c0e387cf0bb617bc39b80a104da1e043c2904310461edc2898a631482278c0a38b80806f0d4c14d82711b2a393c738815b1bc64e4c10e803700d103de14d8d971da6379477082d1030a39440cb900504ce3b5c87b91f30a560bbc21c40eb9be2397478b8ecd068a3b72074c3cb006502ce12c80b281cf39cc74d8edd1dc2068c76d8ed5043a180435088cc8167094c059403b9e2a37cc6d28d23007502ce01983c5059a08dc17382db00d60a3414983cb1f5a0e9c2358325067a039c251844701d202cc0758da71b1a363c6c28d7303de01fc00740eb81d60d448f240eb9ca63a740238eee81d33eb46cb8e731ca23a6c7698edd1bca3a2410e80d50565039e78a8df300763692059c17b1b4502667288e9b1bca3b840a58eda80d70b9c019806b013209545de82db053621dc28a851d0842480c01288bd0052412495a409980d600cc1308099051e0f2c059409980d600cc17383cb013102ce28a903302e10266021848b0cc6098428a80e302e101ae01983cb0a2a0964149828d00560d041d39399040e01ac041c165004901ae6f9803b9cbe3c640c5803b1dbd017e6fa86a11bdd015676681c502e500ce019805505260a3c02f8f0b1d923c343518ea30c02088478486f304c208dc73c8567206601aa03cc02b13c6162c0ee89de80d73e544668ef280ab00cc02a806b027201e406d8bbc80f300ac174813905260b34130824101cd01ae019829300f2015401582db05d20a3c166800900d6026412a80db26ce020a03cc33900f1026609c82610132043481984eb1fba4ac204cc02b04c209040048139035d01ae004803300aa00ac174823705260a3c16683a700d6095406d936700f2020e06d8091059a074c3ba925915f64204899850d1166073416e864f17763aac1788e9480f33b341688d9515923b4401a807680d70e9c004802b0de60984120806b00f2063481e90330166020c01292b10d5e43242b385310b1a420c41a883d0fa21ecc95883a7001210841e090b301320c8c62f8a470b5a323204cc5c90d3e290c62e8c0d0bc60262041c083004902ce02881cd14522f8c8c88c5080f30984819802b001201e49b3826104820094210808317fe02cc3db87bd208603a47d1845681d32cd409889f48107183c327811f1e3101e60e6802480d7056c03e8ecd05a239c45648571001d015614982cd00aa01ac17482e713be4dec01582dd004d01ae14982cd001201ac04880db05d20b9c131802a80d70154149828f05ce09845539033277e4ac202ac05500bf036c0f1405580aa0a4c166826104820ba4173816913bd0156149800900aa1574174802b01b6033c04882cd044501560048293051e0b341308241046e00ac173804d00aa36946ca86a31b4d015602883a700aa37cc73f814f1e31015602883a70de62a9c819815b0b921abc351858b006237d2028cf1504063c5a026c9df159e464454e403380a20cc411b82db005601ac02a825500be020c2158091074e367c72c813b027e00cc7478e791e12159c7858151084e10340268ee707820754012404d809a0aa43ed84690ef601e417982488107020c785802501ee445c17240839b3e39640198f0b066205440d9818d03923bcc01283fd1e0e079c4b38f0d06323bf202fc05100d6015412a802b05d20cc4166805f022e054c012405f80a201540d9802b05d208dc04180ed084e017c3bf83d1071a226a02fc0a701520cc40d9805f22ca0e341398c490595020e028806b00aa095401582db05d20b34004895d066205440d981c9004a020c0a18e5f260a39542a683c107fa394c72d81e712ce08b42a18e56810736947f2825080ab0b6c17482cd015603a4015808301560904198805481072f5405581b301d603a4041842a81d702ac00481b907bd020e19881c115da2f54055802b036603a4076805f084e0e3480583d108c61b8c0418c2e80d701440d9802b05b60ba411b8331059a277c0ca8091154e01ac0758f0b08560024111820d032503ae19880ff01d6088a07fc9df041a2a4a035c05103660b3411b8aa713be00ac198818d074e03fc73c8f091e16367c7648e592716012c019806b0b161ca42e482dd0f5d03fe166823705d20b6c0ca80ff00121dfc1e890f3113503fe048802b05d20cc40d982cd01fe03b411140ff812200ac174833103660b34a198aa713be07242108223039a083407f8a9b153a2a443548a94832b02ac074842b0366))) (q (q (ReplayFast.packedGroup 6 0xa6012801382ca04ba007c331001e1bcc001823f04b2094c014829100260f2c88083a7094e00d42519001097e08d475e8e851d7e37847578e970ac2169c10f860103b100d61d38515084200d4023c017018100d66c98ebd1d7e3abc0228eb88027126409c80128067364c758864d1d5d00a6015834104a60964007846b000608fc11483a705323eb4014803309460f2c021855f006a12fc2d582bf05060af48e786870946086438481e1019e00ac23583c50032223c16a82d7030e08bc05684c70d32132c1a687851046143c0de40379b4619446d340359d763af47428ebf1bc23934757807f00ed00ce001800f04b2094c0148299047e122c22180330b560a64245844300660a0c15f846b0796157c0fc80250f2a389c2d940339f5a1bcc90e81bf1b263aec75e8e851d7e37847268eb51d62087c2d3807306b2035c2ff8bce805304e48e980138de60f1427b8fa11e263c3c75c86510051003e198800303d61bcc192825904a6003c1488013006629e401a9001136e07ca01ad101005900ce00186f303d609641298325001e0a44009823f265e4404016900114b2010409682c714b2010412c83c1190244049978421018202e428d8285012a046c012402d847e487411a849507a1004e11f81390216040c0098a79005a22a43fb819f0afe016c04783e707a613c43698fd8805b13dc014cda11bde3c3c93e8ee88027042c11f8fc103fe2962007c167125a0a641388108801b3c545ae8e211659000e00182e900660b9c8f7803305d2003c009800305ce0e0c00682db1c4e00ec97282fd0052036c082830508560984252808b042a40f421288e9070200b2014c29b134a10f421280bb083222ea006c877277e073a001c03307964e3c1e283a700260ba4007818d046e0b3417382db008e000c78a8da51cfe3c6476f8eed1e4200d40068f1102be145472f80ed1e7200a4a308577014201da006c3d90d4a21ec30085ff0f9e062c78187b3041d000e019823700260e9c1e282e9001e0b9c02382db07964e3c0c6846b059a01340af8515053601ec138802b006e0244213840d00a2017c02e800d07f2000a006c51500f60244213840d00ba018c0338da71b0a366c18c800d1b39019e9c980c30125018e7778e531dc60c640068ee480bb365c739805d1da5017e03d938f00f23b72028c0510d46369c7408eef00bb012c061403781da4e3c01b404d85ce0f1423582cd026e017c02680db134a3ddc02e805f026e0954165816f030208547ce8c0104be0844013404d878a0f2c23582cd039e286c0b28d87051e03e4162821504c249640158241193a01342dd8c51189a28b44ca8062808f3b341688ecf1b2a3b44738804b008a3b2c0af8515234e028a022c0350806086c35085290a75004e1748331001f003c0198cad05ce004c16d82cd0d8600ec19c8155005500ee3618c25016e3c6476786a51e21004e12c800f046e00cc23582cd0026011478a8df31b4a348c96c8e7f1dbe03d477c803b1d9e09840158c9d010243444e0838080774b64146829300750116009800f05ce0b6c01982cd008e01140af8082808b47bc3618067008a0ce2033c0b71849011e009800f05ce00cc1468293066647bc2b886f302ca02640389399077230940358047126203f475540478d42011c7524013801e0b9c01985b5002601f436180671be63c64788819d0d4a2ce44fb8b0d023a2982033c0330b6a004c03e82e7001e0b6c16693bf008b1b0c02f8c25005606a413082411c4e129c14d808901a60c1c022806900ce35c459c89f714062c32033c3b300ce248c6f38eef014a394a034cda31222019c4fb405f8d4637e2009c0330b6a1bcc00782e705b6033c11b82cd051a0a4c7d680131be639fc78c818b1cbe3c4430080d50332479c4e790590e8e094c34d8789005607a4749401386663eb418a85b508d601a403880b300ea0ddc129832500563f9402f8a3b00ce004c56786cf153902ce7d68da71b0a35cc6c8814b1b4101d603883b31246379c7778e9d0296394a038cdf11cba3c5c753814b1e1d01a67d685b508d6009c0348c2506ee1704710806f00bf022c02f806b00e201d478940718d42051473d86d30c0204f2034c0271f5a30942808e2100d6017c034806f9b4e1a846d0406b9cc21a8472d4069804e17b42e0899f00d224c40904069a7261a843488ee91cf63a941f88355043a180430180d50db6055c21b839b00de47e2007c03300d221dc9c7809101660e9c17380cf046e0f140078f151b4a39fc7768f211dbe3c64014cecf0052397c147815f00e2062a014c03512ae1f143e3924500ee1da4388864b048e449c344400f80d202cc03582e700660f1443b938f074e08dc007828f02be150412a92b501ce3f941b280b72011003e01983c510ee4e3c1d382db046e0a6c03d802900f2003c6ca8da71b0a1a8c05a85ff04aa259c6ce400f853609c443b8091019e11ac9c9800f0806109c206802b0126028c0618e531dde4b0c77486a3016a00342ff8ee48187159c42a82a90d761f6c3e880af0e5a20d455292530b1a0d7439e40a39c9e3b44761943912ad024e73a943906d5003e258933506d21f143e587c90ed2212c4208093001e4a0c1238147015e1cf455240939ce215b474040799b46397473e8f171dd601449c98953216e02d492287c50f922e9c29487d11082) (ReplayFast.packedGroup 6 0x3afc75a85ff0a2a086c75c40078016001400d8003003e00c42528033047e4b94003851528ea09746f4802480670b0425f4007800a000c00f8033001608fc9728ae5000e00ba019cab5047e4b9428a947502e1006e235801f001200ac0058003000a1074019858300620a74079801b0362145401380c70c12278445788510ea200d43528da11db60eb4774403598ce28ec0918abc806708fc3c892e48063007c12d8259005f0094009c515002500b69df829c8053364c75d83b91d5d008e11f921d025100566c981191d5d002e00580050029008675d8d9307663ac200cc23f15ca04a2005c003053a000c005802b06620ccc0b3846b09360062005c00b003f0014215400b8006085c093800508ce05843a2812525ed000e15b823d0005001601680290016008c002801f052e008414182bb005e095401e800b0b32164c00f858703be51fc2818101035606dc8a4812d230e09f40438114805f007c00580050b0e156c0108261294e0152010c01f0016166c00285870ab612fc010402d8472002a014c005003e0a72011c00b0b26166411c83cf000a007c01193310016166c2c38d8305f612fc3a4927915ee365476882d11d92167473840238016007c2ad858700430e9c757914d002f3ab475e8ebf053a1a8c1538f910a5214f2002c00b079e161c005855b003e166c18a802101e6094c12c8331066600a401582390b32033c1488583000a12fc14f82cf0046005c0c7402383ee0fa41f585b1099600940f7802302923c2c76c84071bd9008e4ef811112560cfc3df81ec800b15c40b583a71b263af47578ebf01be37847428e97004605d47378353018a0114300843311a21c340bb85a705f21f140258871000900a6010801f02720a4412c800b0ab6161c0b5859b0472425c25f8023874e364c75780df123a39ba010c021003e002c199832506620f3c14c8271125a2a4c5428abd13ca2952010c01f00160f3c0b3401f847a002a007c2930cd1002e0108587000608fc007800b0046124424b8107003e2e1404282611f7248f4071847c803f161c001800b001e007c011c587000619a400540218b0e003c001829c803f125c235802b013600660288027004206844d9400b8b0e000c007802d001600cc014823f045200ac1e583c5005e155c1208019010a3d1c00988df0b5608c498682c5049e008a00cc01f1c4e11ac5ea8515094603b40ed8019206e0d1c9588c4b0bae1a3486b826a805f2e1414e4029806a00c412a83cb094e00fc0178028807f10840234035806209541e5802b006a0954021829508d608fc004855f03b6128c0dd824f0d0d00c62ab8031013e0f2c2a081708063155c1e5846b00560a5401880090abe128c0ed86870cfa0f1421381e51f6100c611f822900560244067803f01de06b401881411b2900fe06689d7174a0ad48c780248067002c001823f005a003c01f8255006601341e884bf2156016c162808d01f5016e4968bd5017a0372026c255003e0a7411f822900560f04026823116460b14036824b011a093c02d89b71e123c2c6cf8ef31dce3e542d291a70ca5016e10a81830c81013606689d7056a1bc48f185c911bd00ce001803f04aa002c015802d001e0e9c0bf8571097e00cc02681d7193a4ac4899404d800612fc007804c80673b346ca82d11d9e3b240ad8de300662dc40e386570561015664e80fa809b07aca539080807f002c001823f005a003c2ab84bf007e2e1405480a703760a5201fc0ef0122000c11f8229005600c45de892c806736540a48ec88063033c4ef80af01921ce4821883301e21b241878a99150e0c5c87e400b805600b40078003001600c412a83cb007d00c62358ebd1d76364c2ab809110ee3abc8a683c51d6200cc00f8031084e03b40f0840d055202bc18e80c90696053460340338aae21dc757914d1d7a3ab41d3829d013e150415381631d7100c621080608017000c75d8ebd0a9a364c11f802b005a003c1d38eb70066090412a8de1009a06340188eaf2156037c00589e91c9a01b416240319d763af42a683c11b2637840188eb71d763ac402a932d0336373c22391910959015681e945303d6016a026c003001e00b4019825502fe00fe06f802480673af411f82290056155c0488033003e2e1449689df154e08940c940338aae2ef414e402d800600b411f800f006600fc0ac815d009a10441528231097d0136085823f0aae043c14b403f8056000c016800f26621264235803302720e9c14a83c900aa12fc84e802705120684860402d800600cc016823f097e06d48558d8302ce003c18680e1007e150422e8107094226c43ce92b517523c1a01fc00f0aae093c2af83fe805b000c0b3800f061a00b4026823f00fa07ac01f9435243223ec999935121010136001800f00660a5c2ab830d02ce00b403e83c1009a09fc25f404d83d63fa41868c9d210223ec09a40338006003c9988139074e01347568ebd271e3abc02e83c500660a9c14e405d9d5e08fc75e816707a242ac153921d038644ca026c3cb00ba000c00793311b0600b402682551d5a00fc36f88fb06210136001813907820132016c1b5065600b202ec00307c1003e199800e80b7364c75d8eb71d62150c75a404d9b263aec75b8de11d7e1b9c758400f801e013424b846b00060c540158051804207ec013404d801e000c1c94035a3fe)) (q (ReplayFast.packedGroup 5 0x36413b80130002009c0048c250de200ac2ed8341052e36b48e285dd05f6187c4c6816d060606242df844b0bee069c0d240138002000c14e400f80060044003801f0016001400a812b026500060088005000e009c00f8009184a1bc401585db0682002c001825904a6096c1928331019e0004079829102d6003c7578eb70072378474280df1d7a3afc74b8073108a1a4430087770e1a404430286470585003e01385db068245640138009184a1bc4095800f238a19c42c1861f0cea10c2000c25b04b20044003800300263abc72680df1d7a0d942aa87cf0e9e24b46c980010961004e00c8259087e096c18a8011000a007c00385090056002c00186430256032c7578eb701be24b41b340118056001400380270bb6007c0048c250682002c0018011002600c400d8eaf1d5a453400e8ead1d7e005c3528eb903fa021200ec0f308d6009c61286f1019e14cc238898b294e3dc460581470c4a1a4c1d8401b80220066003800b002b00148ac4013800600c414e40118022197c009801f001a1c1c0038005002a097404f803a802b0024439802e8023004c00f800d0006002c11f8707052e229400a8575003a4e340088053220205f410a83d68027007c00680f300061074383846b000e002c002825904b60cc414880132202005411c827b06c100566db823e801b000c14e801f0006001c0158259000a002461280270a2a2f545108bdb093a2c42003c007001a0014001802c801b0014001801f000e00342ad800b064a0cc400a82910031005600a855b00120064496827103d6042200ac55b0256008a006c007000600140168015000e156c001823f00160014198800d00820744880932f094a14b41518234801b0cc412d8015000e156c0018877003e0024005801b004214540068da5006e01bc63d400d80ca009c2c4800c8037013c0034015800e156c001823f10ee007c383879b0a3e005414b826100ae36da00ac01f0e0e001c2ad8003047e002c1988015220236da00ac325003e001c2ad8003047e007414c4007803e000c002800700360b9495f8015053a00a4a258033086a4784a1480bf00b2104c01289510b8e2efc0554025804a486495840298036000c0038005001600ac00f82e5052e0a741858015257e0024383812b083a09dc06c80971b5a0394a1482fb019e104c0b69219005200948cf8035076e05246f28ee113be102c04e8a6114961a7434980b0806b366c6cb83fb1ae500a619d80248037001c00f8003000a0964129825b05ca4afc00a801b097e08cc88c401b883a244c13b94290476104c0244007803e002c00180050036001c95e80291d5e10d4045914d1d7a) (q (ReplayFast.packedGroup 2 0x2c2ad8007004e0c540f581788017156c3344009800200149df800c800300ac0028007004e176c00f8009184a002c00180110002004c0078ead1d6e3afc01386a318462f6c32786090be5004e00980010022007c001812b002a039445640158016033c00580070006004400f812b000a107448187070226) (ReplayFast.packedGroup 0 0xa000c000802d000a000c01580010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29321 : (runProg 6 (evenMask 217) (s29321,get4 s29321 0) p29321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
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
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h18 h42 h68 h82 h84 h86 h88 h90 h102 h104 h106 h122
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29321 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R (R Z4827 u72 72) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1934,(R (R (R Z5737 u42 42) u96 96) u106 106),Z1934,Z1934⟩,⟨(R u49 Z2921 49),Z6979,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1264 90),Z4992,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2263 u42 42),(R Z5860 u120 120),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3154 127),(R (R (R Z7187 u18 18) u82 82) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z486,Z4152,Z486,Z486⟩,⟨Z1473,(R (R Z5139 u96 96) u102 102),Z1473,Z1473⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6187 u18 18) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),(R (R Z7280 u18 18) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4578 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1774,(R Z5604 u96 96),Z1774,Z1774⟩,⟨Z2645,(R Z6728 u68 68),Z2645,Z2645⟩,⟨Z3539,Z7744,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4861 u42 42) u72 72) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2061 104),(R (R (R Z5771 u42 42) u106 106) u120 120),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z3019 63),Z6997,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z270 u22 22),(R Z3978 u72 72),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1343,(R (R Z5014 u42 42) u106 106),Z1343,Z1343⟩,⟨(R Z2290 u106 106),(R Z5986 u68 68),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3194,(R (R Z7221 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R Z4342 u42 42) u87 87) u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5165 u42 42) u106 106),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2503,(R (R Z6223 u18 18) u82 82),Z2503,Z2503⟩,⟨Z3335,Z7368,Z3335,Z3335⟩⟩,⟨⟨Z693,Z4646,Z693,Z693⟩,⟨Z1814,(R (R Z5636 u42 42) u106 106),Z1814,Z1814⟩,⟨(R u49 Z2701 49),(R (R (R Z6760 u18 18) u68 68) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3585,Z7810,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z4899 u72 72),Z1023,Z1023⟩,⟨(R Z2131 u106 106),(R Z5805 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3068,Z7031,Z3068,Z3068⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4030 u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1383,Z5046,Z1383,Z1383⟩,⟨Z2342,Z6050,Z2342,Z2342⟩,⟨Z3227,(R (R Z7238 u18 18) u82 82),Z3227,Z3227⟩⟩,⟨⟨Z579,Z4456,Z579,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5445 u87 87) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),Z6563,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,Z7650,Z3397,Z3397⟩⟩,⟨⟨Z713,(R Z4712 u120 120),Z713,Z713⟩,⟨(R u104 Z1845 104),(R (R (R Z5673 u42 42) u102 102) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2755,(R Z6843 u68 68),Z2755,Z2755⟩,Z3619⟩⟩,⟨⟨⟨Z150,Z3847,Z150,Z150⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4920,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2236,(R (R Z5839 u42 42) u106 106),Z2236,Z2236⟩,⟨Z3114,(R (R (R Z7052 u18 18) u82 82) u122 122),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z434 65),(R Z4086 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1428 84),(R Z5100 u87 87),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2369 u42 42),Z6134,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3256 127),(R (R (R Z7256 u18 18) u82 82) u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4522 u96 96),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5486 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,Z6663,Z2594,Z2594⟩,⟨Z3463,Z7706,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z738 15),(R Z4745 u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1896,(R Z5716 u96 96),Z1896,Z1896⟩,⟨(R u63 Z2823 63),(R (R Z6905 u18 18) u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3727,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),(R (R (R Z4842 u42 42) u72 72) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1944,(R Z5748 u96 96),Z1944,Z1944⟩,⟨(R u113 Z2953 113),Z6983,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3882,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1271 90),Z5000,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2268 u42 42),(R Z5869 u120 120),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u127 Z3165 127),(R (R Z7192 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4162 u42 42) u106 106),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1492,(R (R Z5145 u96 96) u120 120),Z1492,Z1492⟩,⟨Z2454,(R (R Z6195 u18 18) u82 82),Z2454,Z2454⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7284 u18 18) u82 82),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4596 u42 42) u102 102) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1789,(R (R Z5610 u42 42) u106 106),Z1789,Z1789⟩,⟨Z2664,(R Z6738 u68 68),Z2664,Z2664⟩,⟨Z3553,Z7759,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R (R (R Z4869 u42 42) u72 72) u102 102) u106 106),Z917,Z917⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),Z5788,(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u63 Z3031 63),Z7003,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4000 u72 72),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1351,(R Z5023 u102 102),Z1351,Z1351⟩,⟨Z2295,(R Z6006 u68 68),Z2295,Z2295⟩,⟨Z3198,(R (R Z7225 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z544 79),(R Z4364 u87 87),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1533 90),(R (R (R Z5175 u42 42) u106 106) u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2518 49),(R (R (R Z6230 u18 18) u82 82) u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3355,Z7573,Z3355,Z3355⟩⟩,⟨⟨Z697,(R (R Z4660 u42 42) u106 106),Z697,Z697⟩,⟨Z1820,(R Z5651 u120 120),Z1820,Z1820⟩,⟨(R u49 Z2719 49),(R Z6774 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3593,Z7849,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3820,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1048 u22 22),(R Z4906 u87 87),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2191,(R (R Z5811 u102 102) u120 120),Z2191,Z2191⟩,⟨Z3079,(R (R Z7038 u18 18) u82 82),Z3079,Z3079⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4040 u72 72) u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1392,Z5052,Z1392,Z1392⟩,⟨Z2347,Z6070,Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R (R Z7243 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z585,Z4466,Z585,Z585⟩,⟨(R Z1628 u24 24),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2540 113),Z6586,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3413,Z7665,Z3413,Z3413⟩⟩,⟨⟨Z718,Z4720,Z718,Z718⟩,⟨Z1852,(R (R Z5689 u42 42) u106 106),Z1852,Z1852⟩,⟨Z2767,(R Z6851 u68 68),Z2767,Z2767⟩,Z3635⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3858,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1150 u24 24),(R Z4962 u87 87),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2241,(R (R Z5843 u42 42) u106 106),Z2241,Z2241⟩,⟨(R Z3121 u122 122),Z7133,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u65 Z446 65),Z4100,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5118 u102 102),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2384,Z6147,Z2384,Z2384⟩,⟨(R u127 Z3261 127),(R (R Z7261 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z616 u68 68),(R Z4534 u96 96),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z1735,(R (R (R Z5490 u42 42) u87 87) u106 106),Z1735,Z1735⟩,⟨(R u49 Z2606 49),Z6679,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3498,Z7723,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z744 79),(R Z4756 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1913,(R (R Z5721 u96 96) u102 102),Z1913,Z1913⟩,⟨(R u127 Z2849 127),(R (R Z6909 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z768 15),(R Z4848 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2002 u40 40),(R Z5752 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2961 u122 122),Z6988,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z247,Z3886,Z247,Z247⟩,⟨(R u90 Z1320 90),(R Z5004 u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2276,(R Z5954 u68 68),Z2276,Z2276⟩,⟨Z3182,(R (R Z7198 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨Z512,(R Z4178 u120 120),Z512,Z512⟩,⟨Z1497,(R (R Z5150 u42 42) u106 106),Z1497,Z1497⟩,⟨(R Z2478 u40 40),(R (R Z6203 u18 18) u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3320,(R (R Z7288 u18 18) u82 82),Z3320,Z3320⟩⟩,⟨⟨Z677,(R Z4615 u102 102),Z677,Z677⟩,⟨Z1798,(R Z5619 u102 102),Z1798,Z1798⟩,⟨(R u84 Z2682 84),(R (R (R Z6751 u18 18) u68 68) u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3560,Z7764,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z951 84),(R (R (R Z4883 u42 42) u72 72) u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2104 u42 42),(R (R (R Z5796 u42 42) u102 102) u106 106),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3049 127),Z7010,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4010 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1361,(R Z5028 u102 102),Z1361,Z1361⟩,⟨Z2319,(R Z6014 u68 68),Z2319,Z2319⟩,⟨Z3211,(R (R Z7229 u18 18) u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z555 79),(R Z4428 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5187 u120 120),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2527 113),Z6330,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3373,Z7639,Z3373,Z3373⟩⟩,⟨⟨Z705,(R (R (R Z4664 u42 42) u106 106) u120 120),Z705,Z705⟩,⟨Z1827,(R Z5655 u96 96),Z1827,Z1827⟩,⟨(R u113 Z2733 113),(R Z6824 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3828,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1075 u87 87),Z4911,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2217,(R (R Z5815 u102 102) u120 120),Z2217,Z2217⟩,⟨Z3086,(R (R Z7043 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z408 1),(R Z4064 u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1401,Z5056,Z1401,Z1401⟩,⟨Z2352,Z6090,Z2352,Z2352⟩,⟨(R u63 Z3244 63),(R (R (R Z7247 u18 18) u82 82) u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z589,(R (R Z4488 u42 42) u106 106),Z589,Z589⟩,⟨Z1659,(R (R Z5464 u87 87) u102 102),Z1659,Z1659⟩,⟨(R u49 Z2544 49),Z6595,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3434,Z7692,Z3434,Z3434⟩⟩,⟨⟨Z723,Z4730,Z723,Z723⟩,⟨(R Z1868 u68 68),Z5704,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u86 Z2788 86),(R Z6879 u68 68),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3863,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1235,Z4981,Z1235,Z1235⟩,⟨Z2249,(R (R (R Z5847 u42 42) u106 106) u120 120),Z2249,Z2249⟩,⟨(R u63 Z3125 63),(R (R Z7177 u18 18) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4112 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,Z5125,Z1452,Z1452⟩,⟨(R Z2397 u106 106),Z6159,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3266 63),(R (R Z7266 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4548 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5504 u87 87),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2622 113),(R Z6713 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3505,(R Z7731 u122 122),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1920 u102 102),(R (R (R Z5725 u42 42) u96 96) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2880 u40 40),(R (R Z6914 u18 18) u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4855 u72 72) u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u104 Z2009 104),(R Z5759 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6992,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z258,(R (R Z3946 u42 42) u106 106),Z258,Z258⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R Z5009 u96 96) u120 120),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨Z2286,(R (R (R Z5963 u18 18) u68 68) u82 82),Z2286,Z2286⟩,⟨Z3188,(R (R Z7216 u18 18) u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z519 15),(R Z4324 u87 87),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1504,(R (R (R Z5158 u42 42) u102 102) u106 106),Z1504,Z1504⟩,⟨(R u104 Z2494 104),(R (R Z6215 u18 18) u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3325,(R (R (R Z7292 u18 18) u82 82) u122 122),Z3325,Z3325⟩⟩,⟨⟨Z689,(R (R Z4624 u42 42) u106 106),Z689,Z689⟩,⟨Z1809,(R (R Z5632 u42 42) u106 106),Z1809,Z1809⟩,⟨(R u84 Z2689 84),(R (R (R Z6755 u18 18) u68 68) u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3575,Z7789,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3797,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2121,(R (R (R Z5800 u42 42) u102 102) u106 106),Z2121,Z2121⟩,⟨(R u127 Z3057 127),Z7025,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4022 u42 42) u72 72) u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1370,(R (R (R Z5039 u42 42) u106 106) u120 120),Z1370,Z1370⟩,⟨Z2329,(R Z6023 u68 68),Z2329,Z2329⟩,⟨Z3223,(R (R Z7234 u18 18) u82 82),Z3223,Z3223⟩⟩,⟨⟨Z565,(R (R Z4444 u42 42) u106 106),Z565,Z565⟩,⟨Z1553,Z5192,Z1553,Z1553⟩,⟨(R u113 Z2531 113),Z6474,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,Z7644,Z3392,Z3392⟩⟩,⟨⟨Z709,(R Z4682 u120 120),Z709,Z709⟩,⟨Z1834,(R Z5661 u96 96),Z1834,Z1834⟩,⟨(R u113 Z2744 113),(R Z6834 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4916,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2224,(R (R Z5821 u42 42) u106 106),Z2224,Z2224⟩,⟨Z3092,(R (R Z7048 u18 18) u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z420 1),(R Z4077 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5093 u87 87) u102 102),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2362,(R (R Z6103 u18 18) u82 82),Z2362,Z2362⟩,⟨(R u127 Z3250 127),(R (R Z7252 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z595,(R Z4504 u120 120),Z595,Z595⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5478 u87 87) u102 102) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2568 113),Z6622,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3456,(R Z7696 u122 122),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z731 15),(R Z4739 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1875,(R (R Z5708 u96 96) u102 102),Z1875,Z1875⟩,⟨(R u63 Z2814 63),Z6891,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3873,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1259 u26 26),(R Z4988 u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2259,(R (R (R Z5851 u42 42) u106 106) u120 120),Z2259,Z2259⟩,⟨(R u63 Z3140 63),(R (R Z7183 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4132 u87 87),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1465,Z5134,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6174 u18 18) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z7270 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4564 u42 42) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5591 u42 42) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2633 113),(R Z6721 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3524,Z7738,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4801 u72 72) u87 87),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1930,(R (R (R Z5733 u42 42) u96 96) u106 106),Z1930,Z1930⟩,⟨(R (R Z2884 u24 24) u40 40),Z6972,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3724,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1941,(R Z5742 u96 96),Z1941,Z1941⟩,⟨(R u49 Z2927 49),Z6980,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1265 90),(R Z4993 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2264 u42 42),Z5862,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u127 Z3162 127),(R (R Z7189 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4154 u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1479,(R Z5140 u96 96),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6190 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z7281 u18 18) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4580 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1786,(R (R Z5605 u96 96) u120 120),Z1786,Z1786⟩,⟨Z2647,(R Z6729 u68 68),Z2647,Z2647⟩,⟨Z3540,Z7746,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4863 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R (R Z5772 u42 42) u106 106),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u63 Z3024 63),Z6998,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z272 u22 22),(R Z3980 u72 72),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1344,Z5015,Z1344,Z1344⟩,⟨(R Z2291 u106 106),(R Z5994 u68 68),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3195,(R (R Z7222 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4344 u42 42) u87 87) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5170,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2511 49),(R (R Z6225 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3341,Z7389,Z3341,Z3341⟩⟩,⟨⟨Z694,(R (R Z4652 u42 42) u106 106),Z694,Z694⟩,⟨Z1815,(R (R Z5637 u42 42) u106 106),Z1815,Z1815⟩,⟨(R u49 Z2705 49),(R (R (R Z6761 u18 18) u68 68) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3587,Z7813,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3814,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1037,(R (R Z4901 u72 72) u120 120),Z1037,Z1037⟩,⟨(R Z2133 u106 106),(R Z5807 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3071,Z7032,Z3071,Z3071⟩⟩,⟨⟨Z354,(R Z4034 u72 72),Z354,Z354⟩,⟨Z1388,Z5047,Z1388,Z1388⟩,⟨Z2343,Z6059,Z2343,Z2343⟩,⟨(R Z3228 u122 122),(R (R Z7239 u18 18) u82 82),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z580,(R Z4458 u120 120),Z580,Z580⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5447 u42 42) u87 87) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),Z6571,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3399,Z7655,Z3399,Z3399⟩⟩,⟨⟨Z714,Z4714,Z714,Z714⟩,⟨Z1846,(R (R Z5677 u102 102) u120 120),Z1846,Z1846⟩,⟨Z2761,(R Z6844 u68 68),Z2761,Z2761⟩,Z3620⟩⟩,⟨⟨⟨Z152,Z3848,Z152,Z152⟩,⟨Z1141,(R Z4953 u87 87),Z1141,Z1141⟩,⟨Z2237,(R (R (R Z5840 u42 42) u106 106) u120 120),Z2237,Z2237⟩,⟨(R Z3118 u122 122),Z7107,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4088 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1429 84),Z5115,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2371 u42 42),Z6135,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3257 127),(R (R Z7257 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z613 u68 68),(R (R (R Z4526 u42 42) u96 96) u106 106),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1712,(R Z5487 u87 87),Z1712,Z1712⟩,⟨(R u49 Z2595 49),Z6666,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3464,Z7707,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z741 15),(R Z4747 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1897,(R (R (R (R Z5718 u42 42) u96 96) u102 102) u106 106),Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R (R Z6906 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3729,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R Z4845 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1950 u40 40),(R Z5749 u96 96),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2955 113),Z6984,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3883,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,Z5001,Z1287,Z1287⟩,⟨Z2273,Z5871,Z2273,Z2273⟩,⟨(R u127 Z3166 127),(R (R Z7193 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4164 u42 42) u106 106),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1494,(R Z5146 u96 96),Z1494,Z1494⟩,⟨(R Z2475 u40 40),(R (R Z6198 u18 18) u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3317,(R (R Z7285 u18 18) u82 82),Z3317,Z3317⟩⟩,⟨⟨Z669,(R Z4606 u102 102),Z669,Z669⟩,⟨Z1791,Z5611,Z1791,Z1791⟩,⟨(R Z2670 u20 20),(R Z6744 u68 68),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3555,Z7760,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,(R (R Z4874 u72 72) u102 102),Z934,Z934⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R (R Z5789 u42 42) u102 102) u106 106),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨(R u63 Z3035 63),Z7005,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4002 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1355,(R Z5025 u102 102),Z1355,Z1355⟩,⟨Z2300,(R Z6007 u68 68),Z2300,Z2300⟩,⟨Z3199,(R (R (R Z7226 u18 18) u82 82) u122 122),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z545 79),Z4422,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u86 Z1534 86),(R (R Z5176 u42 42) u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2524 49),(R (R (R Z6231 u18 18) u82 82) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,Z7592,Z3357,Z3357⟩⟩,⟨⟨Z702,(R (R (R Z4661 u42 42) u106 106) u120 120),Z702,Z702⟩,⟨Z1821,Z5652,Z1821,Z1821⟩,⟨(R u113 Z2727 113),(R Z6818 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1057 86),Z4908,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2193,(R Z5812 u102 102),Z2193,Z2193⟩,⟨Z3082,(R (R Z7040 u18 18) u82 82),Z3082,Z3082⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4042 u72 72),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1393,Z5053,Z1393,Z1393⟩,⟨Z2348,Z6078,Z2348,Z2348⟩,⟨(R u63 Z3237 63),(R (R Z7244 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z586,(R Z4470 u96 96),Z586,Z586⟩,⟨Z1629,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1629,Z1629⟩,⟨Z2541,Z6587,Z2541,Z2541⟩,⟨Z3417,Z7688,Z3417,Z3417⟩⟩,⟨⟨Z720,(R Z4722 u120 120),Z720,Z720⟩,⟨(R u104 Z1855 104),(R (R (R Z5690 u42 42) u106 106) u120 120),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2775 u22 22),(R Z6853 u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3637⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3860,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1151 u24 24),(R Z4964 u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2242,(R (R (R Z5844 u42 42) u106 106) u120 120),Z2242,Z2242⟩,⟨Z3122,Z7163,Z3122,Z3122⟩⟩,⟨⟨(R u65 Z447 65),Z4106,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1436 90),(R (R Z5120 u42 42) u106 106),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2390,Z6150,Z2390,Z2390⟩,⟨(R u127 Z3263 127),(R (R Z7262 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z617 u68 68),(R Z4538 u96 96),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R Z1736 u42 42),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2609 49),Z6683,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3500,Z7724,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4757 u72 72) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1917,(R (R (R Z5722 u96 96) u102 102) u120 120),Z1917,Z1917⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6911 u18 18) u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z785 79),(R (R Z4849 u72 72) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2004 104),(R (R (R Z5754 u42 42) u102 102) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2966,Z6989,Z2966,Z2966⟩⟩,⟨⟨Z249,(R Z3894 u72 72),Z249,Z249⟩,⟨(R u90 Z1326 90),(R (R (R Z5005 u42 42) u96 96) u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2277,(R Z5958 u68 68),Z2277,Z2277⟩,⟨Z3184,(R (R Z7200 u18 18) u82 82),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z513 15),(R Z4180 u120 120),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1499,Z5151,Z1499,Z1499⟩,⟨(R Z2479 u40 40),(R (R Z6210 u18 18) u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3321,(R (R (R Z7289 u18 18) u82 82) u122 122),Z3321,Z3321⟩⟩,⟨⟨Z679,(R Z4616 u102 102),Z679,Z679⟩,⟨Z1799,(R Z5621 u102 102),Z1799,Z1799⟩,⟨(R u84 Z2683 84),(R (R (R Z6752 u18 18) u68 68) u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3561,Z7766,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z952 84),(R (R (R Z4884 u42 42) u72 72) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2105 u42 42),(R (R (R Z5797 u42 42) u102 102) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3050 127),Z7011,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4012 u72 72),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1364,(R (R Z5036 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2326,(R Z6015 u68 68),Z2326,Z2326⟩,⟨Z3213,(R (R Z7230 u18 18) u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z556 79),Z4432,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5189,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2528 113),Z6334,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,Z7640,Z3375,Z3375⟩⟩,⟨⟨Z706,(R (R Z4668 u42 42) u106 106),Z706,Z706⟩,⟨Z1828,(R (R (R Z5656 u42 42) u96 96) u106 106),Z1828,Z1828⟩,⟨(R u113 Z2738 113),(R Z6825 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4913,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2218,(R Z5816 u102 102),Z2218,Z2218⟩,⟨Z3087,(R (R Z7044 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z411 1),Z4070,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1404,(R Z5089 u87 87),Z1404,Z1404⟩,⟨Z2356,Z6094,Z2356,Z2356⟩,⟨(R u63 Z3247 63),(R (R Z7248 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z590,Z4498,Z590,Z590⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5466 u42 42) u87 87) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z6607,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,Z7693,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z726 15),(R Z4733 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,(R Z5705 u120 120),Z1871,Z1871⟩,⟨(R u86 Z2797 86),(R Z6881 u68 68),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3864,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1247,(R Z4982 u102 102),Z1247,Z1247⟩,⟨Z2250,(R (R Z5848 u42 42) u106 106),Z2250,Z2250⟩,⟨(R u63 Z3127 63),(R (R Z7178 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,Z4114,Z459,Z459⟩,⟨Z1455,Z5126,Z1455,Z1455⟩,⟨(R Z2398 u102 102),Z6162,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3267 63),(R (R Z7267 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4550 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5508 u87 87),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2623 113),(R (R (R Z6714 u18 18) u68 68) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3506,Z7733,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z750 79),(R Z4764 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1922 u102 102),(R (R Z5729 u96 96) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2881 u24 24),(R (R Z6915 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z811,(R (R Z4857 u72 72) u96 96),Z811,Z811⟩,⟨(R u104 Z2010 104),(R (R Z5768 u42 42) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6993,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z260,Z3971,Z260,Z260⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R Z5010 u96 96),(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨Z2287,(R Z5967 u68 68),Z2287,Z2287⟩,⟨Z3189,(R (R Z7217 u18 18) u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z524 15),(R Z4332 u87 87),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1510,(R Z5159 u102 102),Z1510,Z1510⟩,⟨(R u104 Z2495 104),(R (R Z6218 u18 18) u82 82),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3326,Z7353,Z3326,Z3326⟩⟩,⟨⟨Z690,(R Z4638 u120 120),Z690,Z690⟩,⟨Z1810,(R (R Z5633 u42 42) u106 106),Z1810,Z1810⟩,⟨(R u84 Z2693 84),(R (R (R Z6756 u18 18) u68 68) u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3577,Z7794,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1005 84),(R (R (R Z4888 u42 42) u72 72) u106 106),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2122,(R (R (R Z5801 u42 42) u102 102) u106 106),Z2122,Z2122⟩,⟨(R u127 Z3061 127),Z7027,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4024 u42 42) u72 72) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,(R (R Z5040 u42 42) u106 106),Z1371,Z1371⟩,⟨Z2330,Z6030,Z2330,Z2330⟩,⟨(R Z3224 u122 122),(R (R Z7235 u18 18) u82 82),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z567,Z4448,Z567,Z567⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5436 u42 42) u87 87) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),Z6495,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3393,Z7647,Z3393,Z3393⟩⟩,⟨⟨Z710,Z4686,Z710,Z710⟩,⟨Z1838,(R Z5662 u96 96),Z1838,Z1838⟩,⟨(R u113 Z2745 113),(R Z6835 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4917,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2229,(R (R Z5822 u42 42) u106 106),Z2229,Z2229⟩,⟨Z3094,(R (R Z7049 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z423 1),(R Z4078 u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5094 u87 87),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2363,Z6110,Z2363,Z2363⟩,⟨(R u127 Z3252 127),(R (R Z7253 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z603,Z4510,Z603,Z603⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5479 u87 87) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z6655,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3458,Z7697,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4740 u72 72) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1892,(R (R (R Z5710 u42 42) u96 96) u106 106),Z1892,Z1892⟩,⟨(R u63 Z2815 63),Z6896,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3874,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1260 u26 26),Z4989,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2260,(R (R Z5852 u42 42) u106 106),Z2260,Z2260⟩,⟨(R u127 Z3151 127),(R (R Z7184 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4140,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1468,(R Z5135 u120 120),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6175 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R (R (R Z7271 u18 18) u82 82) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4568,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,(R Z5598 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R Z6722 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3525,Z7739,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1931,(R (R (R Z5734 u42 42) u96 96) u106 106),Z1931,Z1931⟩,⟨(R (R Z2885 u24 24) u40 40),Z6974,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z762 15),(R Z4836 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1942,(R Z5746 u96 96),Z1942,Z1942⟩,⟨(R u49 Z2932 49),(R Z6981 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1267 90),(R (R Z4995 u42 42) u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2265 u42 42),Z5865,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u127 Z3163 127),(R (R Z7190 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4156 u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1490,(R (R (R Z5141 u42 42) u96 96) u106 106),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6191 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),(R (R (R Z7282 u18 18) u82 82) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4593 u42 42) u102 102) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1787,(R Z5607 u96 96),Z1787,Z1787⟩,⟨Z2652,(R (R (R Z6731 u18 18) u68 68) u82 82),Z2652,Z2652⟩,⟨Z3542,Z7754,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4866 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R Z5773 u42 42) u106 106),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨(R u63 Z3025 63),Z6999,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z3992 u72 72) u87 87),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1349,Z5019,Z1349,Z1349⟩,⟨(R Z2292 u106 106),(R Z5995 u68 68),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3196,(R (R Z7223 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z539 79),(R Z4348 u87 87),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5173 u42 42) u106 106),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2514 49),(R (R Z6226 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3351,Z7440,Z3351,Z3351⟩⟩,⟨⟨Z695,(R (R Z4656 u42 42) u106 106),Z695,Z695⟩,⟨Z1817,Z5648,Z1817,Z1817⟩,⟨(R u49 Z2706 49),(R (R (R Z6762 u18 18) u68 68) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R Z7817 u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3816,Z88,Z88⟩,⟨Z1038,(R (R Z4902 u72 72) u120 120),Z1038,Z1038⟩,⟨(R Z2134 u106 106),(R (R Z5808 u102 102) u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3073,Z7034,Z3073,Z3073⟩⟩,⟨⟨Z364,(R Z4036 u72 72),Z364,Z364⟩,⟨Z1389,Z5050,Z1389,Z1389⟩,⟨Z2344,Z6066,Z2344,Z2344⟩,⟨(R Z3229 u122 122),(R (R Z7240 u18 18) u82 82),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z581,(R Z4460 u120 120),Z581,Z581⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5452 u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),Z6579,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3403,Z7657,Z3403,Z3403⟩⟩,⟨⟨Z715,Z4716,Z715,Z715⟩,⟨(R u104 Z1849 104),(R Z5678 u102 102),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2764,(R Z6845 u68 68),Z2764,Z2764⟩,Z3632⟩⟩,⟨⟨⟨Z156,Z3849,Z156,Z156⟩,⟨Z1142,(R (R Z4955 u87 87) u96 96),Z1142,Z1142⟩,⟨Z2238,(R (R Z5841 u42 42) u106 106),Z2238,Z2238⟩,⟨(R Z3119 u122 122),Z7114,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4096 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1430,(R Z5116 u96 96),Z1430,Z1430⟩,⟨Z2377,Z6139,Z2377,Z2377⟩,⟨(R u127 Z3259 127),(R (R Z7259 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z614,(R (R (R Z4528 u42 42) u96 96) u106 106),Z614,Z614⟩,⟨(R Z1733 u42 42),(R (R (R Z5488 u42 42) u87 87) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2597 49),Z6667,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,Z7710,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z742 79),(R Z4749 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1911,(R (R Z5719 u96 96) u102 102),Z1911,Z1911⟩,⟨Z2829,(R (R Z6907 u18 18) u82 82),Z2829,Z2829⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3732,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u15 Z766 15),(R (R Z4846 u72 72) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1977,(R (R Z5750 u96 96) u120 120),Z1977,Z1977⟩,⟨(R u113 Z2956 113),Z6986,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3884,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1315 90),(R Z5002 u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2274,(R Z5872 u120 120),Z2274,Z2274⟩,⟨Z3175,(R (R Z7194 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u90 Z502 90),Z4168,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1495,(R Z5147 u96 96),Z1495,Z1495⟩,⟨(R Z2476 u40 40),(R (R Z6199 u18 18) u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3318,(R (R (R Z7286 u18 18) u82 82) u122 122),Z3318,Z3318⟩⟩,⟨⟨Z671,(R (R Z4610 u102 102) u120 120),Z671,Z671⟩,⟨Z1796,Z5615,Z1796,Z1796⟩,⟨(R Z2671 u20 20),(R (R (R Z6748 u18 18) u68 68) u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3557,Z7761,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3769,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R (R Z4875 u72 72) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2083,(R Z5791 u102 102),Z2083,Z2083⟩,⟨(R u63 Z3037 63),Z7006,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z300,(R Z4004 u72 72),Z300,Z300⟩,⟨Z1356,(R (R Z5026 u102 102) u120 120),Z1356,Z1356⟩,⟨Z2317,(R Z6010 u68 68),Z2317,Z2317⟩,⟨Z3200,(R (R Z7227 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z550 79),Z4424,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1535 86),(R (R Z5177 u42 42) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2525 113),Z6307,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,Z7633,Z3359,Z3359⟩⟩,⟨⟨Z703,(R (R (R Z4662 u42 42) u106 106) u120 120),Z703,Z703⟩,⟨Z1822,(R Z5653 u96 96),Z1822,Z1822⟩,⟨(R u113 Z2731 113),(R Z6819 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1058 86),Z4909,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2204,(R Z5813 u102 102),Z2204,Z2204⟩,⟨Z3083,(R (R Z7041 u18 18) u82 82),Z3083,Z3083⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4046 u72 72),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1394,(R Z5054 u120 120),Z1394,Z1394⟩,⟨Z2350,Z6082,Z2350,Z2350⟩,⟨(R u63 Z3238 63),(R (R Z7245 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z587,Z4476,Z587,Z587⟩,⟨(R Z1630 u24 24),(R (R Z5462 u87 87) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2542 49),Z6591,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,Z7689,Z3418,Z3418⟩⟩,⟨⟨Z721,(R Z4724 u120 120),Z721,Z721⟩,⟨(R u104 Z1856 104),(R (R Z5691 u42 42) u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2776 u22 22),(R Z6854 u68 68),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3639⟩⟩,⟨⟨⟨Z194,Z3861,Z194,Z194⟩,⟨(R Z1153 u24 24),(R Z4965 u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2247,(R (R Z5845 u42 42) u106 106),Z2247,Z2247⟩,⟨(R Z3123 u122 122),Z7167,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u65 Z449 65),Z4108,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1440 84),Z5123,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6151,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3264,(R (R Z7263 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨Z618,(R (R Z4542 u96 96) u120 120),Z618,Z618⟩,⟨(R Z1737 u42 42),(R (R (R Z5492 u42 42) u87 87) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2610 49),Z6691,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3501,(R Z7726 u122 122),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z747 79),(R Z4758 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1918 u102 102),(R (R Z5723 u96 96) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2860,(R (R Z6912 u18 18) u82 82),Z2860,Z2860⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3745,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2006 104),(R Z5757 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2986 u42 42),Z6990,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z251,Z3902,Z251,Z251⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5007 u96 96),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2278,(R Z5959 u68 68),Z2278,Z2278⟩,⟨Z3185,(R (R (R Z7201 u18 18) u82 82) u122 122),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z517 15),Z4186,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1500,Z5155,Z1500,Z1500⟩,⟨(R u104 Z2491 104),(R (R Z6211 u18 18) u82 82),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3323,(R (R Z7290 u18 18) u82 82),Z3323,Z3323⟩⟩,⟨⟨Z682,(R Z4617 u102 102),Z682,Z682⟩,⟨Z1800,(R Z5623 u102 102),Z1800,Z1800⟩,⟨Z2687,(R (R (R Z6753 u18 18) u68 68) u82 82),Z2687,Z2687⟩,⟨Z3572,Z7774,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z969 u87 87),(R (R (R Z4885 u42 42) u72 72) u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2107 u42 42),(R (R (R Z5798 u42 42) u102 102) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3051 127),Z7012,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4014 u72 72) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1366,(R (R Z5037 u42 42) u106 106),Z1366,Z1366⟩,⟨Z2327,(R Z6019 u68 68),Z2327,Z2327⟩,⟨Z3217,(R (R Z7232 u18 18) u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z557 79),(R Z4436 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1545 90),(R Z5190 u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2529 113),Z6342,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3376,(R Z7642 u122 122),Z3376,Z3376⟩⟩,⟨⟨Z707,(R (R Z4672 u42 42) u106 106),Z707,Z707⟩,⟨Z1832,(R Z5659 u96 96),Z1832,Z1832⟩,⟨(R u113 Z2739 113),(R Z6829 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4914 u42 42) u106 106),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2219,(R (R Z5818 u42 42) u106 106),Z2219,Z2219⟩,⟨Z3089,(R (R Z7045 u18 18) u82 82),Z3089,Z3089⟩⟩,⟨⟨(R u1 Z414 1),Z4072,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,(R Z5090 u87 87),Z1413,Z1413⟩,⟨Z2357,(R Z6098 u122 122),Z2357,Z2357⟩,⟨(R u127 Z3248 127),(R (R Z7249 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z591,Z4500,Z591,Z591⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z5474 u42 42) u87 87) u102 102) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z6611,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,Z7694,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4736 u72 72) u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1873,(R Z5706 u120 120),Z1873,Z1873⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6884 u18 18) u82 82),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3866,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1248,(R (R Z4984 u42 42) u106 106),Z1248,Z1248⟩,⟨Z2251,(R (R Z5849 u42 42) u106 106),Z2251,Z2251⟩,⟨(R u63 Z3128 63),(R (R Z7179 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z460,Z4116,Z460,Z460⟩,⟨Z1457,Z5128,Z1457,Z1457⟩,⟨(R (R Z2399 u102 102) u106 106),Z6163,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3268 63),(R (R Z7268 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4554 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1761 u102 102),(R Z5587 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2624 113),(R Z6719 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,Z7736,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z751 79),(R Z4766 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,(R Z5731 u96 96),Z1923,Z1923⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6916 u18 18) u82 82) u122 122),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4858 u72 72) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2013 104),(R (R Z5769 u42 42) u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6995,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z262,(R Z3974 u72 72),Z262,Z262⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),(R Z5011 u96 96),(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨Z2288,(R Z5970 u68 68),Z2288,Z2288⟩,⟨Z3190,(R (R Z7218 u18 18) u82 82),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4336 u87 87) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1516,(R (R Z5162 u102 102) u120 120),Z1516,Z1516⟩,⟨(R u104 Z2497 104),(R (R Z6219 u18 18) u82 82),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3327,Z7365,Z3327,Z3327⟩⟩,⟨⟨Z691,(R Z4640 u120 120),Z691,Z691⟩,⟨Z1812,(R (R Z5634 u42 42) u106 106),Z1812,Z1812⟩,⟨(R Z2694 u120 120),(R (R (R Z6758 u18 18) u68 68) u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3578,Z7806,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4890 u72 72),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2128,(R Z5803 u102 102),Z2128,Z2128⟩,⟨(R u127 Z3062 127),Z7028,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4026 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1381,(R (R Z5041 u42 42) u106 106),Z1381,Z1381⟩,⟨Z2338,(R (R Z6034 u18 18) u82 82),Z2338,Z2338⟩,⟨(R Z3225 u122 122),(R (R Z7236 u18 18) u82 82),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z573,Z4452,Z573,Z573⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5441 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),Z6522,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3394,Z7648,Z3394,Z3394⟩⟩,⟨⟨Z711,Z4704,Z711,Z711⟩,⟨(R Z1841 u40 40),(R (R Z5665 u42 42) u106 106),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2750,(R Z6836 u68 68),Z2750,Z2750⟩,Z3617⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3843,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4918 u120 120),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2230,(R Z5835 u120 120),Z2230,Z2230⟩,⟨Z3096,(R (R Z7050 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z426 1),(R Z4079 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1423 90),(R (R (R Z5095 u42 42) u87 87) u106 106),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2364,Z6118,Z2364,Z2364⟩,⟨(R u127 Z3253 127),(R (R Z7254 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z604,(R (R Z4518 u96 96) u102 102),Z604,Z604⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5480 u87 87) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),Z6658,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3460,Z7700,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4742 u72 72) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1893,(R (R Z5714 u96 96) u120 120),Z1893,Z1893⟩,⟨(R u63 Z2820 63),(R (R Z6901 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3875,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1261,Z4990,Z1261,Z1261⟩,⟨Z2261,(R Z5857 u120 120),Z2261,Z2261⟩,⟨(R u127 Z3152 127),(R (R Z7185 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4144,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1470,Z5136,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6182 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z7278 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4572,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,(R (R Z5599 u96 96) u102 102),Z1770,Z1770⟩,⟨(R u113 Z2635 113),(R Z6726 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,Z7742,Z3536,Z3536⟩⟩,⟨⟨Z758,(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),Z758,Z758⟩,⟨Z1932,(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),Z1932,Z1932⟩,⟨Z2912,Z6977,Z2912,Z2912⟩,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3726,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z763 15),(R (R Z4838 u72 72) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1943,(R (R Z5747 u96 96) u120 120),Z1943,Z1943⟩,⟨(R u113 Z2952 113),Z6982,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1268 90),(R Z4999 u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2266 u42 42),Z5868,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u127 Z3164 127),(R (R Z7191 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z496,Z4158,Z496,Z496⟩,⟨Z1491,(R Z5144 u96 96),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6194 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3296 127),(R (R Z7283 u18 18) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4594 u42 42) u102 102) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1788,(R Z5608 u102 102),Z1788,Z1788⟩,⟨Z2655,(R Z6737 u68 68),Z2655,Z2655⟩,⟨Z3543,Z7757,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4867 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),Z5775,(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨(R u63 Z3030 63),Z7001,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z3998 u72 72),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1350,(R (R (R Z5022 u42 42) u102 102) u106 106),Z1350,Z1350⟩,⟨(R Z2294 u106 106),(R Z5999 u68 68),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3197,(R (R Z7224 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z543 79),(R Z4356 u87 87),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1532 90),(R (R Z5174 u42 42) u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2515 49),(R (R Z6227 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,Z7448,Z3352,Z3352⟩⟩,⟨⟨Z696,(R (R Z4657 u42 42) u106 106),Z696,Z696⟩,⟨Z1818,(R Z5650 u120 120),Z1818,Z1818⟩,⟨(R u49 Z2707 49),(R (R (R (R Z6763 u18 18) u68 68) u82 82) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,Z7844,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1046 u22 22),(R Z4903 u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2189,(R Z5810 u102 102),Z2189,Z2189⟩,⟨Z3074,(R (R Z7037 u18 18) u82 82),Z3074,Z3074⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4038 u72 72) u120 120),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1390,(R Z5051 u120 120),Z1390,Z1390⟩,⟨Z2345,Z6069,Z2345,Z2345⟩,⟨(R u63 Z3232 63),(R (R Z7242 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z582,Z4464,Z582,Z582⟩,⟨(R Z1627 u24 24),(R (R (R Z5455 u87 87) u96 96) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2538 113),Z6583,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3412,Z7663,Z3412,Z3412⟩⟩,⟨⟨Z716,Z4718,Z716,Z716⟩,⟨(R u104 Z1850 104),Z5685,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2765,(R Z6846 u68 68),Z2765,Z2765⟩,Z3633⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,⟨Z1148,(R (R (R Z4959 u42 42) u87 87) u106 106),Z1148,Z1148⟩,⟨Z2240,(R (R Z5842 u42 42) u106 106),Z2240,Z2240⟩,⟨(R Z3120 u122 122),Z7123,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z441 65),Z4098,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5117,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2378,Z6146,Z2378,Z2378⟩,⟨(R u127 Z3260 127),(R (R Z7260 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z615 u68 68),(R Z4530 u96 96),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R Z1734 u42 42),(R (R (R Z5489 u42 42) u87 87) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2598 49),Z6675,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,(R Z7711 u122 122),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z743 79),(R Z4755 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1912,(R (R Z5720 u96 96) u102 102),Z1912,Z1912⟩,⟨(R u127 Z2846 127),(R (R Z6908 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R Z4847 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2001 u40 40),(R (R Z5751 u96 96) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2958 113),Z6987,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z244,Z3885,Z244,Z244⟩,⟨(R u90 Z1317 90),(R (R Z5003 u96 96) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2275,(R (R Z5887 u18 18) u82 82),Z2275,Z2275⟩,⟨Z3177,(R (R Z7197 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R Z507 u106 106),Z4176,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1496,(R Z5148 u102 102),Z1496,Z1496⟩,⟨Z2477,(R (R Z6202 u18 18) u82 82),Z2477,Z2477⟩,⟨Z3319,(R (R Z7287 u18 18) u82 82),Z3319,Z3319⟩⟩,⟨⟨Z676,(R Z4614 u102 102),Z676,Z676⟩,⟨Z1797,(R (R (R Z5618 u42 42) u102 102) u106 106),Z1797,Z1797⟩,⟨Z2681,(R (R (R Z6749 u18 18) u68 68) u82 82),Z2681,Z2681⟩,⟨Z3559,Z7763,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z35,Z3771,Z35,Z35⟩,⟨(R Z941 u20 20),(R (R (R Z4876 u42 42) u72 72) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2099,(R Z5794 u102 102),Z2099,Z2099⟩,⟨(R u127 Z3045 127),Z7007,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4006 u72 72) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1357,(R Z5027 u102 102),Z1357,Z1357⟩,⟨Z2318,(R Z6011 u68 68),Z2318,Z2318⟩,⟨Z3201,(R (R Z7228 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z551 79),(R Z4426 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1536,Z5181,Z1536,Z1536⟩,⟨(R u113 Z2526 113),Z6326,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,Z7638,Z3372,Z3372⟩⟩,⟨⟨Z704,(R (R (R Z4663 u42 42) u106 106) u120 120),Z704,Z704⟩,⟨Z1826,(R (R Z5654 u96 96) u102 102),Z1826,Z1826⟩,⟨(R u113 Z2732 113),(R Z6820 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3827,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1059 86),(R Z4910 u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2214,(R (R Z5814 u102 102) u120 120),Z2214,Z2214⟩,⟨Z3085,(R (R Z7042 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨Z406,Z4052,Z406,Z406⟩,⟨Z1400,(R Z5055 u120 120),Z1400,Z1400⟩,⟨Z2351,Z6086,Z2351,Z2351⟩,⟨(R u63 Z3241 63),(R (R Z7246 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z588,Z4482,Z588,Z588⟩,⟨(R Z1631 u24 24),(R (R Z5463 u87 87) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2543 49),Z6594,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,Z7691,Z3420,Z3420⟩⟩,⟨⟨Z722,(R Z4726 u120 120),Z722,Z722⟩,⟨(R u104 Z1861 104),(R (R Z5692 u42 42) u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2778 u22 22),(R Z6875 u68 68),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3862,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1154 u24 24),(R Z4980 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2248,(R (R Z5846 u42 42) u106 106),Z2248,Z2248⟩,⟨Z3124,(R (R Z7176 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),(R Z4110 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,(R Z5124 u120 120),Z1447,Z1447⟩,⟨(R (R Z2396 u102 102) u106 106),Z6158,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3265 63),(R (R (R Z7264 u18 18) u82 82) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4546 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1754,(R (R (R Z5493 u42 42) u87 87) u106 106),Z1754,Z1754⟩,⟨(R u113 Z2621 113),Z6703,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3503,Z7727,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4759 u72 72) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1919 u102 102),(R (R Z5724 u96 96) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2870,(R (R Z6913 u18 18) u82 82),Z2870,Z2870⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z791 79),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2007 104),(R (R Z5758 u102 102) u120 120),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6991 u122 122),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z256,Z3943,Z256,Z256⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),(R Z5008 u96 96),(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨Z2285,(R (R (R Z5962 u18 18) u68 68) u82 82),Z2285,Z2285⟩,⟨Z3186,(R (R Z7215 u18 18) u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z518 15),(R Z4320 u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1503,Z5156,Z1503,Z1503⟩,⟨Z2492,(R (R Z6214 u18 18) u82 82),Z2492,Z2492⟩,⟨Z3324,(R (R (R Z7291 u18 18) u82 82) u122 122),Z3324,Z3324⟩⟩,⟨⟨Z688,(R Z4618 u102 102),Z688,Z688⟩,⟨Z1808,(R Z5624 u102 102),Z1808,Z1808⟩,⟨(R u84 Z2688 84),(R (R (R Z6754 u18 18) u68 68) u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3574,Z7788,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2108 u42 42),(R (R (R (R Z5799 u42 42) u102 102) u106 106) u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3056 127),Z7014,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4018 u72 72),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1369,(R (R Z5038 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2328,(R Z6022 u68 68),Z2328,Z2328⟩,⟨Z3219,(R (R Z7233 u18 18) u82 82),Z3219,Z3219⟩⟩,⟨⟨Z562,Z4438,Z562,Z562⟩,⟨(R u86 Z1546 86),(R Z5191 u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2530 113),Z6450,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,Z7643,Z3380,Z3380⟩⟩,⟨⟨Z708,Z4678,Z708,Z708⟩,⟨Z1833,(R (R Z5660 u96 96) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2743 113),(R Z6830 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4915,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2223,(R (R (R Z5820 u42 42) u106 106) u120 120),Z2223,Z2223⟩,⟨Z3091,(R (R Z7047 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z415 1),Z4074,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5091 u87 87) u96 96),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2358,(R (R Z6102 u18 18) u82 82),Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R (R Z7251 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z594,(R Z4502 u120 120),Z594,Z594⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5477 u87 87) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),Z6619,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,Z7695,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z728 15),(R Z4738 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1874,Z5707,Z1874,Z1874⟩,⟨Z2806,Z6889,Z2806,Z2806⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3868,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1257 u26 26),Z4987,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2252,(R (R (R Z5850 u42 42) u106 106) u120 120),Z2252,Z2252⟩,⟨(R u63 Z3137 63),(R (R Z7180 u18 18) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4118,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1464,(R (R Z5131 u42 42) u106 106),Z1464,Z1464⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z6170 u18 18) u82 82),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3269 63),(R (R Z7269 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4561 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1762 u106 106),Z5588,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2632 113),(R Z6720 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,Z7737,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z752 79),(R Z4767 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1929,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1929,Z1929⟩,⟨(R (R Z2883 u24 24) u40 40),Z6971,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4859 u72 72) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,(R (R Z5770 u42 42) u106 106),Z2029,Z2029⟩,⟨Z3018,Z6996,Z3018,Z3018⟩⟩,⟨⟨(R Z268 u22 22),(R Z3976 u72 72),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1341,(R Z5012 u102 102),Z1341,Z1341⟩,⟨(R Z2289 u106 106),(R Z5983 u68 68),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3192,(R (R Z7219 u18 18) u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z529 15),(R Z4340 u87 87),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5163 u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u104 Z2498 104),(R (R Z6222 u18 18) u82 82),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3328,Z7366,Z3328,Z3328⟩⟩,⟨⟨Z692,Z4644,Z692,Z692⟩,⟨Z1813,(R (R (R Z5635 u42 42) u106 106) u120 120),Z1813,Z1813⟩,⟨Z2700,(R (R (R Z6759 u18 18) u68 68) u82 82),Z2700,Z2700⟩,⟨Z3579,Z7808,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z4892 u72 72),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R Z2130 u106 106),(R (R Z5804 u102 102) u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),Z7029,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4028 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1382,(R Z5044 u120 120),Z1382,Z1382⟩,⟨Z2340,(R (R Z6035 u18 18) u82 82),Z2340,Z2340⟩,⟨(R Z3226 u122 122),(R (R (R Z7237 u18 18) u82 82) u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z576,Z4454,Z576,Z576⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5443 u87 87) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),Z6559,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,Z7649,Z3395,Z3395⟩⟩,⟨⟨Z712,(R Z4710 u120 120),Z712,Z712⟩,⟨(R Z1844 u40 40),Z5671,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2753,(R Z6839 u68 68),Z2753,Z2753⟩,Z3618⟩⟩,⟨⟨⟨Z146,Z3845,Z146,Z146⟩,⟨(R u86 Z1122 86),Z4919,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2235,Z5837,Z2235,Z2235⟩,⟨Z3105,(R (R Z7051 u18 18) u82 82),Z3105,Z3105⟩⟩,⟨⟨Z429,(R Z4080 u96 96),Z429,Z429⟩,⟨(R u90 Z1424 90),(R Z5098 u87 87),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2368,Z6122,Z2368,Z2368⟩,⟨(R u127 Z3254 127),(R (R Z7255 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z607,(R (R Z4520 u96 96) u102 102),Z607,Z607⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5481 u42 42) u87 87) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2593 u82 82) u122 122),Z6659,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3462,Z7702,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4744 u42 42) u72 72) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1894,(R Z5715 u96 96),Z1894,Z1894⟩,⟨(R u63 Z2821 63),(R (R Z6904 u18 18) u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3876,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1262 90),(R Z4991 u96 96),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2262,Z5859,Z2262,Z2262⟩,⟨(R u127 Z3153 127),(R (R Z7186 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4146 u96 96),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1471,(R Z5138 u96 96),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6186 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z7279 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4576,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1773,(R (R (R Z5601 u42 42) u96 96) u106 106),Z1773,Z1773⟩,⟨(R u113 Z2636 113),(R Z6727 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3538,Z7743,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4811 u72 72) u87 87),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1933,(R (R (R Z5736 u42 42) u96 96) u106 106),Z1933,Z1933⟩,⟨(R u49 Z2920 49),Z6978,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3706⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29321 ok29321)
