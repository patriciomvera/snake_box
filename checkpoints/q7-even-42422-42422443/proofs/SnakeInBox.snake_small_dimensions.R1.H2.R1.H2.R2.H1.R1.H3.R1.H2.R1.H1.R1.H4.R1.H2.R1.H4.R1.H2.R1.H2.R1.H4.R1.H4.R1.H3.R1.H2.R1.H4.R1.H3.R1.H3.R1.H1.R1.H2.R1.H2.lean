import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s26493 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 57349) (lf 57349)) (node (lf 4362346525) (lf 7084360458003596869660) (lf 4362346525) (lf 4362346525)) (node (lf 1035941177349128326) (lf 945860936248999974) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177961) (lf 1062926485121892364) (lf 16175177961) (lf 16175177961))) (node (node (lf 1188963496839159812) (lf 107212048171024) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1941645) (lf 131956025983066) (lf 1941645) (lf 1941645)) (node (lf 14027448465) (lf 13960208444) (lf 14027448465) (lf 14027448465)) (node (lf 16980599003) (lf 828752497564123172) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805715085) (lf 983107) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740197) (lf 860288693024784392) (lf 101716973740197) (lf 101716973740197)) (node (lf 843877) (lf 129756331606111) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 945870282903142450) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269787) (lf 102264245534736) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 860288693830090772) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13282196226605860044900) (lf 936859782294880264) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162419) (lf 1098992671441977412) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597575) (lf 3244397) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 9298239962830412316700) (lf 1351843) (lf 1351843)) (node (lf 1908945) (lf 114360618573866) (lf 1908945) (lf 1908945)) (node (lf 16443662547) (lf 801722101559345172) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624270987) (lf 13086933016) (lf 13624270987) (lf 13624270987)) (node (lf 1581231) (lf 6863008549512073887796) (lf 1581231) (lf 1581231)) (node (lf 16443400341) (lf 909834889686761540) (lf 16443400341) (lf 16443400341)) (node (lf 68727329235005) (lf 909817290856939556) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10134659219) (lf 107214464090164) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 1044909887320743944) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990887) (lf 1062977068226936936) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 936856486981173304) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 10469212184) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221977629) (lf 1062954525352886292) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906726059) (lf 7231862344203410636812) (lf 15906726059) (lf 15906726059)) (node (lf 3522875) (lf 1062963874825601098) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 113261777895476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053955576127045770) (lf 1004411580500721714) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104664576181) (lf 945837291111677972) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1171471) (lf 89620667432988) (lf 1171471) (lf 1171471)) (node (lf 133602945179827) (lf 7084387493895012302902) (lf 133602945179827) (lf 133602945179827)) (node (lf 104576584825608357357895706) (lf 1062957271447494724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056887) (lf 936849888703348774) (lf 1056887) (lf 1056887))) (node (node (lf 10182836929063844724740) (lf 107215269593152) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135801968418983) (lf 1004400582834143244) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852564549) (lf 8559919828922833928200) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 1044936275599786040) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736230924) (lf 16912449560) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564847) (lf 891817740586237988) (lf 1564847) (lf 1564847)) (node (lf 16980484325) (lf 8707664920497642422284) (lf 16980484325) (lf 16980484325)) (node (lf 3293509) (lf 9003074085033454960744) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (node (lf 10994736881380117200906) (lf 12483231802) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 61028197556295) (lf 1004410481391730744) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528440295481) (lf 945837291782946836) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7600842263877932630150) (lf 12885426211) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661834773) (lf 119853210615894) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510321693) (lf 122609506795594) (lf 6510321693) (lf 6510321693)) (node (lf 2056383) (lf 1062963872678117418) (lf 2056383) (lf 2056383))) (node (node (lf 3691175955) (lf 131952334995552) (lf 3691175955) (lf 3691175955)) (node (lf 66524279119897) (lf 105012756447244) (lf 66524279119897) (lf 66524279119897)) (node (lf 7047274567) (lf 936846588155150344) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 13959397436) (lf 3162407) (lf 3162407))) (node (node (lf 1319067) (lf 105561169854488) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 1062972118612672548) (lf 680003) (lf 680003)) (node (lf 16040714415) (lf 7453367388276404027404) (lf 16040714415) (lf 16040714415)) (lf 3342675)))) (node (node (node (node (lf 155655) (lf 3539297) (lf 155655) (lf 155655)) (node (lf 6509830169) (lf 7084387479601361141788) (lf 6509830169) (lf 6509830169)) (node (lf 1712327) (lf 1044940128051331110) (lf 1712327) (lf 1712327)) (node (lf 16175145169) (lf 6567779561946705330196) (lf 16175145169) (lf 16175145169))) (node (node (lf 1138699) (lf 107212852920344) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 983136) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618214931) (lf 6174531644) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846250203) (lf 882795691481989156) (lf 16846250203) (lf 16846250203))) (node (node (lf 14026940553) (lf 16912449603) (lf 14026940553) (lf 14026940553)) (node (lf 134702322573477) (lf 1004410478170505224) (lf 134702322573477) (lf 134702322573477)) (node (lf 876647) (lf 115461539463250) (lf 876647) (lf 876647)) (node (lf 141304157569216) (lf 945853784457363506) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 6107389979) (lf 131951059927056) (lf 6107389979) (lf 6107389979)) (node (lf 138001260044443) (lf 882786897200971796) (lf 138001260044443) (lf 138001260044443)) (node (lf 16175145189) (lf 1062924286098636808) (lf 16175145189) (lf 16175145189)) (node (lf 3326259) (lf 1098986069003305028) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 102266258800686) (lf 1351717) (lf 1351717)) (node (lf 1044949476048404616) (lf 1044940128319766570) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16309182643) (lf 9002812830075578630164) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 131954482479128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1581201) (lf 7084387492795500675124) (lf 1581201) (lf 1581201)) (node (lf 16443285653) (lf 114362363404356) (lf 16443285653) (lf 16443285653)) (node (lf 114852675792889672658288700) (lf 1044949473765949476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161207443) (lf 1080963977066709046) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 1098953083654496264) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925315) (lf 1099005860212703327) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 8707746009480191049784) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569883) (lf 1134992876326060056) (lf 51131384569883) (lf 51131384569883)) (node (lf 11658630518499585720348) (lf 860278799299035172) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16846250155) (lf 8560027917512914272268) (lf 16846250155) (lf 16846250155)) (node (lf 3350935) (lf 115462680313938) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 127005338427527) (lf 12080578612) (lf 127005338427527) (lf 127005338427527)) (node (lf 7315480645) (lf 105015306584114) (lf 7315480645) (lf 7315480645)) (node (lf 16980549813) (lf 1098959680723976212) (lf 16980549813) (lf 16980549813))) (node (node (lf 5301739535) (lf 1134996726765027356) (lf 5301739535) (lf 5301739535)) (node (lf 133603213598867) (lf 8855301948771138011194) (lf 133603213598867) (lf 133603213598867)) (node (lf 1126021967331868874) (lf 1004413780866187334) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 974959) (lf 8707745999584586399782) (lf 974959) (lf 974959))) (node (node (lf 10537312403) (lf 1080977173353726030) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 122604942229516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443580645) (lf 6789068426640514777096) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 9003074058645175894072) (lf 3522845) (lf 3522845))) (node (node (lf 720662262378037388) (lf 837768490630152216) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806208975238779568160) (lf 1004413778584485924) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584211047) (lf 7453313345080875483148) (lf 7584211047) (lf 7584211047)) (lf 3260743))) (node (node (node (lf 13355786375) (lf 107214597963811) (lf 13355786375) (lf 13355786375)) (node (lf 12550758539) (lf 119859653066816) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967755) (lf 114362028589112) (lf 131405666967755) (lf 131405666967755)) (node (lf 13872528070710259515448) (lf 6789149506826970382372) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10035172900632860393480) (lf 13825761358) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64324987412501) (lf 105012756471820) (lf 64324987412501) (lf 64324987412501)) (node (lf 1826911) (lf 1044957722653294666) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 9002839868166017318962) (lf 1958079) (lf 1958079))) (node (node (lf 100065692762246) (lf 138551552344160) (lf 100065692762246) (lf 100065692762246)) (node (lf 105565532897460) (lf 1044957718492545036) (lf 105565532897460) (lf 105565532897460)) (node (lf 16577798375) (lf 828737104401334280) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 129749620588604) (lf 3309863) (lf 3309863))) (node (node (lf 1826977) (lf 98966515908636) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 1004396186532397094) (lf 1728707) (lf 1728707)) (node (lf 70926084186217) (lf 8560172032700990390284) (lf 70926084186217) (lf 70926084186217)) (lf 3539287)))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (node (lf 10805813393) (lf 7600923335263932383260) (lf 10805813393) (lf 10805813393)) (node (lf 1630345) (lf 1099000915765919782) (lf 1630345) (lf 1630345)) (node (lf 7852679251) (lf 936838892378947604) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885804043) (lf 1597464) (lf 2885804043) (lf 2885804043)) (node (lf 11142328850567594852366) (lf 16912449656) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512451469747699730) (lf 127556167467068) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2072701) (lf 7453367401470543560740) (lf 2072701) (lf 2072701))) (node (node (lf 1543675923) (lf 927848737299611694) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 114358336872456) (lf 134702591025301) (lf 134702591025301)) (node (lf 942187) (lf 127556167467100) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 9003074055346641010738) (lf 3219847) (lf 3219847))) (node (node (lf 14698127515) (lf 810727103535677456) (lf 14698127515) (lf 14698127515)) (node (lf 1126004372998013082) (lf 1004413777510744084) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315742795) (lf 6272559594774731063308) (lf 7315742795) (lf 7315742795)) (node (lf 3473719) (lf 909835982554611782) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483101701) (lf 3539313) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 119858445107246) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 58829979639883) (lf 860288695843356722) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727597867109) (lf 828743701471100948) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1946296333) (lf 878297595318222876) (lf 1946296333) (lf 1946296333)) (node (lf 1466419) (lf 8855301945472603127860) (lf 1466419) (lf 1466419)) (node (lf 12617996332616565440534) (lf 1004418178778546244) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141304224719085) (lf 1098968476817260580) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7748434236364146507923) (lf 981891933633462330) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 860277698176778252) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929278100447367282850) (lf 5460866824533992112136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 8707755016679445807160) (lf 3457297) (lf 3457297))) (node (node (lf 33537050976269) (lf 12482723864) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 1004400584444756004) (lf 1564735) (lf 1564735)) (node (lf 68727060930661) (lf 936839991353720844) (lf 68727060930661) (lf 68727060930661)) (node (lf 3473729) (lf 134154378182748) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 119858981978166) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315480589) (lf 1062972119552196658) (lf 7315480589) (lf 7315480589)) (node (lf 8121147479) (lf 8707745989688981749780) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956875) (lf 11677491246) (lf 9731956875) (lf 9731956875)) (node (lf 8929061900174174208146) (lf 9298086860234290741312) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9224371956382669815962) (lf 108858027245638) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 1062963872409681958) (lf 2105595) (lf 2105595))) (node (node (lf 12147990677) (lf 10939531350) (lf 12147990677) (lf 12147990677)) (node (lf 35737953558581) (lf 1004411577950584844) (lf 35737953558581) (lf 35737953558581)) (node (lf 15906676933) (lf 666607517815701512) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 107758314094652) (lf 3490079) (lf 3490079))) (node (node (lf 87971467526284) (lf 98964099989528) (lf 87971467526284) (lf 87971467526284)) (node (lf 11806492703664705568800) (lf 945846088077295652) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 110620845065368920025317422) (lf 8707691942095406694412) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3359055))) (node (node (node (lf 13355901063) (lf 734172510832263184) (lf 13355901063) (lf 13355901063)) (node (lf 1400997) (lf 138551351017536) (lf 1400997) (lf 1400997)) (node (lf 113813078204559) (lf 105015709237304) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056315) (lf 6789203550022498926628) (lf 2056315) (lf 2056315))) (node (node (lf 1224996691971768328) (lf 14631067738) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339638464533) (lf 122608834625599) (lf 31339638464533) (lf 31339638464533)) (node (lf 778319) (lf 1098989372571549770) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 1062947375842558002) (lf 8658067569) (lf 8658067569))) (node (node (lf 31338296188949) (lf 810727101253746704) (lf 31338296188949) (lf 31338296188949)) (node (lf 12886417590) (lf 1098983321835044876) (lf 12886417590) (lf 12886417590)) (node (lf 16040911015) (lf 74772965195784) (lf 16040911015) (lf 16040911015)) (node (lf 3260715) (lf 936859786321412164) (lf 3260715) (lf 3260715))) (node (node (lf 1826971) (lf 10469687324) (lf 1826971) (lf 1826971)) (node (lf 1613957) (lf 1004403883113906214) (lf 1613957) (lf 1613957)) (node (lf 1657395039200723052) (lf 936859782563315724) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3490139)))) (node (node (node (node (lf 1597573) (lf 3260777) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 85768350122012) (lf 303139) (lf 303139)) (node (lf 14027366537) (lf 882810541734133802) (lf 14027366537) (lf 14027366537)) (node (lf 8255332403) (lf 6789167512429386874900) (lf 8255332403) (lf 8255332403))) (node (node (lf 9597722763) (lf 105564055535640) (lf 9597722763) (lf 9597722763)) (node (lf 16040452267) (lf 7600923345159537033262) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970752647314) (lf 134153237332028) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926889558125) (lf 8707745998485074772004) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3422740499) (lf 107214061633582) (lf 3422740499) (lf 3422740499)) (node (lf 1098979476296319124) (lf 105012488011784) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1990885) (lf 129757338239068) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 1062950674377441336) (lf 3318163) (lf 3318163))) (node (node (lf 14698111115) (lf 864770299735310352) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311931) (lf 105013293318164) (lf 68723839311931) (lf 68723839311931)) (node (lf 7181262891) (lf 936830095748923404) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 1098992671576195142) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3309941) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682161262724) (lf 138550143057966) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129206509461643) (lf 882810542271004722) (lf 129206509461643) (lf 129206509461643)) (node (lf 13724918087124272316468) (lf 882786895388966932) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9731940485) (lf 864780749122306076) (lf 9731940485) (lf 9731940485)) (node (lf 92487031301390908245950482) (lf 981883681256456244) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133398278219) (lf 1044942878508122180) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754468946156) (lf 936842192121839654) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 15944596496389) (lf 107214866939962) (lf 15944596496389) (lf 15944596496389)) (node (lf 101717107859607) (lf 1004393985764278284) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047258149) (lf 7305541231908302716936) (lf 7047258149) (lf 7047258149)) (node (lf 3227925) (lf 114361558073400) (lf 3227925) (lf 3227925))) (node (node (lf 85835946946058649289785356) (lf 14630469656) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516143) (lf 122606552842276) (lf 516143) (lf 516143)) (node (lf 16175177963) (lf 6789203536828359393292) (lf 16175177963) (lf 16175177963)) (node (lf 3178821) (lf 1062964968028864594) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 1543577607) (lf 1543577607)) (node (lf 58827831894059) (lf 105565599039546) (lf 58827831894059) (lf 58827831894059)) (node (lf 7315628045) (lf 105015708975160) (lf 7315628045) (lf 7315628045)) (node (lf 16577880247) (lf 8707773011286746021908) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 13087703092) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579237) (lf 9298239982621621616704) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389369947) (lf 1062972120894373958) (lf 8389369947) (lf 8389369947)) (node (lf 2105535) (lf 936856486041649194) (lf 2105535) (lf 2105535))) (node (node (lf 1677910035) (lf 119859854442586) (lf 1677910035) (lf 1677910035)) (node (lf 66524816023607) (lf 122609506287628) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003074085041038983332) (lf 936838891573641224) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227941) (lf 114362765885500) (lf 3227941) (lf 3227941))) (node (node (lf 221207) (lf 864793387331960856) (lf 221207) (lf 221207)) (node (lf 1597507) (lf 122606553104420) (lf 1597507) (lf 1597507)) (node (lf 16040943823) (lf 945832893065166860) (lf 16040943823) (lf 16040943823)) (lf 3539279))) (node (node (node (lf 13745036271623) (lf 878297594512916496) (lf 13745036271623) (lf 13745036271623)) (node (lf 15906201765) (lf 16107044950) (lf 15906201765) (lf 15906201765)) (node (lf 8781650092566125297806) (lf 107764957872188) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255266907) (lf 9002812838871671652388) (lf 8255266907) (lf 8255266907))) (node (node (lf 9731956873) (lf 16107462768) (lf 9731956873) (lf 9731956873)) (node (lf 64325524299813) (lf 860277697908342792) (lf 64325524299813) (lf 64325524299813)) (node (lf 1585320401457348640) (lf 14966980700) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658034785) (lf 8707746006181656166450) (lf 8658034785) (lf 8658034785))) (node (node (lf 10330428900450345598996) (lf 85771570872336) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064422427) (lf 860278798225293332) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076870068535266164902) (lf 936856483759947784) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440943) (lf 945870284111102020) (lf 3440943) (lf 3440943))) (node (node (lf 8191210140627507527822) (lf 10469965852) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736546106338197510) (lf 1004410480183771174) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194349) (lf 1044949472155336716) (lf 16175194349) (lf 16175194349)) (lf 3342685))))) (node (node (node (node (node (lf 90117) (lf 3473761) (lf 90117) (lf 90117)) (node (lf 6509830173) (lf 8043591149838238384156) (lf 6509830173) (lf 6509830173)) (node (lf 14027382981) (lf 1004418176765280294) (lf 14027382981) (lf 14027382981)) (node (lf 17248952557) (lf 1098955282677727244) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731907719) (lf 1080953530431176720) (lf 9731907719) (lf 9731907719)) (node (lf 15906152589) (lf 14630715482) (lf 15906152589) (lf 15906152589)) (node (lf 131955422773392) (lf 13959422012) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980598971) (lf 8560118002699601379364) (lf 16980598971) (lf 16980598971))) (node (node (lf 114909770817677) (lf 1597560) (lf 114909770817677) (lf 114909770817677)) (node (lf 101716973740181) (lf 122604673794056) (lf 101716973740181) (lf 101716973740181)) (node (lf 876645) (lf 129757339058284) (lf 876645) (lf 876645)) (node (lf 17249050865) (lf 114361155420210) (lf 17249050865) (lf 17249050865))) (node (node (lf 3959660571) (lf 105562780467216) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 81368088805396) (lf 102816351084699) (lf 102816351084699)) (node (lf 1621357445551800420) (lf 909801897694150664) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3227955) (lf 945863680062013508) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1204363) (lf 3211631) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 1134992876326813724) (lf 1368227) (lf 1368227)) (node (lf 1712265) (lf 1004418177033715754) (lf 1712265) (lf 1712265)) (node (lf 16443662515) (lf 936846588960456724) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 119859854393368) (lf 11476885643) (lf 11476885643)) (node (lf 1433745) (lf 7084369478396991160372) (lf 1433745) (lf 1433745)) (node (lf 2007237) (lf 909834883244310596) (lf 2007237) (lf 2007237)) (node (lf 68726792364093) (lf 8707773020082839044132) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10403094675) (lf 1080962877555081268) (lf 10403094675) (lf 10403094675)) (node (lf 31339772698647) (lf 1062954524547579912) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892547) (lf 1062977062656868447) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 7748515317645549535288) (lf 3211529) (lf 3211529))) (node (node (lf 33537051025429) (lf 837755296490422296) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311925) (lf 1062930883168428052) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040943819) (lf 7453223273088327909388) (lf 16040943819) (lf 16040943819)) (node (lf 3178813) (lf 1098992671844630602) (lf 3178813) (lf 3178813)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 119858847760436) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1053962173196812426) (lf 909832140035276850) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662517) (lf 81370034962452) (lf 16443662517) (lf 16443662517))) (node (node (lf 1140973579) (lf 107212853477404) (lf 1140973579) (lf 1140973579)) (node (lf 102816485367955) (lf 864791192066850870) (lf 102816485367955) (lf 102816485367955)) (node (lf 138003407855819) (lf 1062972120760156228) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 114360349851686) (lf 1056879) (lf 1056879))) (node (node (lf 10182836931262867980292) (lf 1135012670153392192) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968320663) (lf 860288693293219852) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852564517) (lf 8707493781512778776584) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 1062950674377703480) (lf 3490073) (lf 3490073))) (node (node (lf 86322065875085) (lf 927837185984806936) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 891802892548751396) (lf 1581121) (lf 1581121)) (node (lf 1135039063399416036) (lf 9002812825677532119052) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342661))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (node (lf 12550791339) (lf 138550948364346) (lf 12550791339) (lf 12550791339)) (node (lf 43435743043599) (lf 891817741928415288) (lf 43435743043599) (lf 43435743043599)) (node (lf 70926621122665) (lf 1062930883168403476) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1187857) (lf 12886237248) (lf 1187857) (lf 1187857)) (node (lf 64325524299827) (lf 131949449314400) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725987057693) (lf 111057050501194) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 1062942977796309034) (lf 2023663) (lf 2023663))) (node (node (lf 5838921751) (lf 131954482479200) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023577) (lf 76972190040076) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047274535) (lf 8707664918298619166728) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 127557308317756) (lf 3211559) (lf 3211559))) (node (node (lf 1319063) (lf 1135012667535654936) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 1098983323445657636) (lf 1614019) (lf 1614019)) (node (lf 8855513644349823500462) (lf 936856484028383244) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359063)))) (node (node (node (node (lf 155659) (lf 3162467) (lf 155659) (lf 155659)) (node (lf 4362346513) (lf 837755299040804892) (lf 4362346513) (lf 4362346513)) (node (lf 15638077639) (lf 1062954526560845862) (lf 15638077639) (lf 15638077639)) (node (lf 17248952529) (lf 6789140490831622602772) (lf 17248952529) (lf 17248952529))) (node (node (lf 1812045835) (lf 286744) (lf 1812045835) (lf 1812045835)) (node (lf 61026049810471) (lf 16912449632) (lf 61026049810471) (lf 61026049810471)) (node (lf 63227757748243) (lf 12818546748) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846250171) (lf 114360215633956) (lf 16846250171) (lf 16846250171))) (node (node (lf 14027071633) (lf 16913031292) (lf 14027071633) (lf 14027071633)) (node (lf 134702322573461) (lf 1004411577682149384) (lf 134702322573461) (lf 134702322573461)) (node (lf 942183) (lf 122609640112210) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 1062947375842820146) (lf 3162371) (lf 3162371))) (node (node (lf 10537361555) (lf 9664659472) (lf 10537361555) (lf 10537361555)) (node (lf 855786745484361882) (lf 1004410478975811604) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 131957033582820) (lf 1098953083654471688) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424565) (lf 8707908145663846449220) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1315079680977813508) (lf 105564793733166) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1663051) (lf 1062954526829281322) (lf 1663051) (lf 1663051)) (node (lf 9224480056519836713138) (lf 828743699323617300) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 13087211544) (lf 1155085) (lf 1155085)) (node (lf 1974465) (lf 837768493180338228) (lf 1974465) (lf 1974465)) (node (lf 134154513055892) (lf 122609506746436) (lf 134154513055892) (lf 134154513055892)) (node (lf 114852675792889672121417788) (lf 1062963872275464228) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12013756563) (lf 864793393975787578) (lf 12013756563) (lf 12013756563)) (node (lf 65424633258007) (lf 860268902083624972) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925283) (lf 1099008064269221996) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 9002893914660080746552) (lf 3244301) (lf 3244301))) (node (node (lf 33537319477269) (lf 11677319192) (lf 33537319477269) (lf 33537319477269)) (node (lf 11658900736126696767540) (lf 1004393987374891044) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 15772246187) (lf 8707601870102859120652) (lf 15772246187) (lf 15772246187)) (node (lf 3375425) (lf 1062964974739882066) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298439) (lf 138550545711156) (lf 127005875298439) (lf 127005875298439)) (node (lf 5033730061) (lf 122607492628530) (lf 5033730061) (lf 5033730061)) (node (lf 16443547829) (lf 7453367392674450538516) (lf 16443547829) (lf 16443547829))) (node (node (lf 5301723147) (lf 1135014318951071772) (lf 5301723147) (lf 5301723147)) (node (lf 6863008549520194945170) (lf 9298140900131284402234) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999919527894007962) (lf 114362497622086) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 974911) (lf 936857585284857894) (lf 974911) (lf 974911))) (node (node (lf 12147925139) (lf 1135020368882270286) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 882810539720867852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15638241477) (lf 666607515668217864) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 909834881834975292) (lf 3359007) (lf 3359007))) (node (node (lf 87971467575444) (lf 864790088797028376) (lf 87971467575444) (lf 87971467575444)) (node (lf 11806492703664705601592) (lf 114360215920676) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584211023) (lf 936849886958518284) (lf 7584211023) (lf 7584211023)) (lf 3293511))) (node (node (node (lf 11208351879) (lf 13086933027) (lf 11208351879) (lf 11208351879)) (node (lf 15772115115) (lf 12885688384) (lf 15772115115) (lf 15772115115)) (node (lf 114912858300559) (lf 114361558097976) (lf 114912858300559) (lf 114912858300559)) (node (lf 13872496543863466164280) (lf 936839992964333604) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1224988445433233416) (lf 1335382) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 33538930286629) (lf 122606687084582) (lf 33538930286629) (lf 33538930286629)) (node (lf 794719) (lf 1062960575552520266) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 882803388063383602) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 13745439023113) (lf 131952335061104) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565532897460) (lf 1062954524816015372) (lf 105565532897460) (lf 105565532897460)) (node (lf 15638257863) (lf 8707691939896383438856) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 134148203970620) (lf 3162411) (lf 3162411))) (node (node (lf 1269911) (lf 102265050841116) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 860285396503117862) (lf 1613893) (lf 1613893)) (node (lf 13577380161132323242088) (lf 8707745985290935238668) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3359067)))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 1138821) (lf 1138821)) (node (lf 12953329821) (lf 864776896805077020) (lf 12953329821) (lf 12953329821)) (node (lf 15637995657) (lf 860285396771553322) (lf 15637995657) (lf 15637995657)) (node (lf 7852679219) (lf 738671708923527188) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033287691) (lf 107214061027352) (lf 5033287691) (lf 5033287691)) (node (lf 11142328850567594819598) (lf 7084360467899201519662) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668770955282) (lf 129755190755388) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727732084845) (lf 936856485638996004) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1812111379) (lf 107214061355054) (lf 1812111379) (lf 1812111379)) (node (lf 134702322458773) (lf 122609506254856) (lf 134702322458773) (lf 134702322458773)) (node (lf 106994141370981130044981282) (lf 127550328922204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 882806686598266936) (lf 3260675) (lf 3260675))) (node (node (lf 12550627475) (lf 810727104206766096) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 114362028294164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742763) (lf 6567707499954620760076) (lf 7315742763) (lf 7315742763)) (node (lf 3506487) (lf 114362497597510) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630585349) (lf 3178869) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 11677728814) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 58829174300683) (lf 1004403883919212594) (lf 58829174300683) (lf 58829174300683)) (node (lf 68727597867061) (lf 8560117993903508357140) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887580933094851559428) (lf 878301993364799516) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 32439284441139) (lf 864790092555223092) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104422856248672278) (lf 107764958068804) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609606975724) (lf 8707908128071660404772) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1220629) (lf 102265520914490) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 738667311078342668) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315726437) (lf 6272523563778688778248) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 936859785516105784) (lf 3490065) (lf 3490065))) (node (node (lf 51129237020685) (lf 12885426200) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 860288694903832612) (lf 532543) (lf 532543)) (node (lf 8389533805) (lf 6789167508031340363788) (lf 8389533805) (lf 8389533805)) (node (lf 3506497) (lf 1062977069367787624) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 12214599734) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315628101) (lf 1098976173398417458) (lf 7315628101) (lf 7315628101)) (node (lf 8121147447) (lf 9002893894868871446548) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956871) (lf 13087653934) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 981890277923536960) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510321755) (lf 122608834805830) (lf 6510321755) (lf 6510321755)) (node (lf 2105591) (lf 9002812842170206535722) (lf 2105591) (lf 2105591))) (node (node (lf 12147925125) (lf 13087014998) (lf 12147925125) (lf 12147925125)) (node (lf 31339772813337) (lf 909832137485139980) (lf 31339772813337) (lf 31339772813337)) (node (lf 15906676901) (lf 8707529810309797806088) (lf 15906676901) (lf 15906676901)) (node (lf 3522847) (lf 1062957271447273532) (lf 3522847) (lf 3522847))) (node (node (lf 270359) (lf 1135006070465789976) (lf 270359) (lf 270359)) (node (lf 12953526433) (lf 1004418176631062564) (lf 12953526433) (lf 12953526433)) (node (lf 16175194347) (lf 9002839847275296391180) (lf 16175194347) (lf 16175194347)) (lf 3408207))) (node (node (node (lf 13356032135) (lf 878287698908119056) (lf 13356032135) (lf 13356032135)) (node (lf 1400973) (lf 13825212494) (lf 1400973) (lf 1400973)) (node (lf 131405532717199) (lf 1044940129259290680) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389615707) (lf 801730897652367396) (lf 8389615707) (lf 8389615707))) (node (node (lf 79724190736521) (lf 14631329882) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864357) (lf 1004379691844468744) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827035) (lf 115462680338514) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 1098976173398392882) (lf 8658067553) (lf 8658067553))) (node (node (lf 31337759285257) (lf 864770297587499024) (lf 31337759285257) (lf 31337759285257)) (node (lf 12886417588) (lf 1098955282677751820) (lf 12886417588) (lf 12886417588)) (node (lf 16577781959) (lf 1062924286098374664) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 909834883042984004) (lf 3309867) (lf 3309867))) (node (node (lf 1237135) (lf 119857237147676) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 105014501015590) (lf 1630279) (lf 1630279)) (node (lf 1657395039200723048) (lf 909804096717406220) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3539291)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 1134992876326535196) (lf 319523) (lf 319523)) (node (lf 1908933) (lf 882798991828877354) (lf 1908933) (lf 1908933)) (node (lf 7718199347) (lf 765693306687799316) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403029131) (lf 107215269134360) (lf 10403029131) (lf 10403029131)) (node (lf 11745419407) (lf 9298023799943902789678) (lf 11745419407) (lf 11745419407)) (node (lf 1728709) (lf 891820491177246788) (lf 1728709) (lf 1728709)) (node (lf 70926889558077) (lf 9002893903664964468772) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3422773267) (lf 837768497676632116) (lf 3422773267) (lf 3422773267)) (node (lf 1098977826827436180) (lf 74773166784520) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1876163) (lf 134153237332060) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 1098979471933276216) (lf 3326211) (lf 3326211))) (node (node (lf 14698373275) (lf 864770301345923088) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504349) (lf 81370236551188) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040960235) (lf 8707529812508821061644) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 1062958370959097926) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3342709) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 100067638165556) (lf 1368103) (lf 1368103)) (node (lf 129207314768011) (lf 882803389875388466) (lf 129207314768011) (lf 129207314768011)) (node (lf 13724936101522781798452) (lf 891794094777925652) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10537279629) (lf 927848736091652124) (lf 10537279629) (lf 10537279629)) (node (lf 92487031319405306755432466) (lf 9298140896832749518900) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398278171) (lf 1044942872669577284) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105000128748) (lf 801731997163995174) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 29139004497941) (lf 1135009371618508858) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 860280996711710732) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852630117) (lf 7453115184498247565320) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 1044949475108126776) (lf 3277077) (lf 3277077))) (node (node (lf 85837127537679366701088780) (lf 786456) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581247) (lf 882810541331480612) (lf 1581247) (lf 1581247)) (node (lf 16980484331) (lf 801717703512834060) (lf 16980484331) (lf 16980484331)) (node (lf 3195205) (lf 8707908153360427843666) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 2617319431) (lf 2617319431)) (node (lf 10994520702000933650442) (lf 12482953274) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1495245658788495372) (lf 122607895019576) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16577781943) (lf 114359142154260) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222791) (lf 12215148598) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579221) (lf 1135012667536113728) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241869853) (lf 1098987173548294214) (lf 6241869853) (lf 6241869853)) (node (lf 2056439) (lf 882798991627550762) (lf 2056439) (lf 2056439))) (node (node (lf 1677910023) (lf 1080983770423492698) (lf 1677910023) (lf 1677910023)) (node (lf 66524279136281) (lf 945860934504169484) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892455) (lf 738665111853760520) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 111056849027132) (lf 3260709) (lf 3260709))) (node (node (lf 221199) (lf 1135009369000722456) (lf 221199) (lf 221199)) (node (lf 565315) (lf 1044940127917113380) (lf 565315) (lf 565315)) (node (lf 16040943791) (lf 76971988451340) (lf 16040943791) (lf 16040943791)) (lf 3162451))) (node (node (node (lf 13745036271621) (lf 927848735286345744) (lf 13745036271621) (lf 13745036271621)) (node (lf 15906201741) (lf 983126) (lf 15906201741) (lf 15906201741)) (node (lf 8781650092566125265038) (lf 107758515421244) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8255135803) (lf 828752495416639524) (lf 8255135803) (lf 8255135803))) (node (node (lf 14026940559) (lf 16107724912) (lf 14026940559) (lf 14026940559)) (node (lf 64325524299797) (lf 1004392885984198664) (lf 64325524299797) (lf 64325524299797)) (node (lf 12987084341976450695200) (lf 127557309030504) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034753) (lf 9002893911361545863218) (lf 8658034753) (lf 8658034753))) (node (node (lf 10330428896601853558792) (lf 95667175669776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 32439015923739) (lf 1004393986301149204) (lf 32439015923739) (lf 32439015923739)) (node (lf 1908841) (lf 7748515291257270468616) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 114362363379780) (lf 3457327) (lf 3457327))) (node (node (lf 1318945) (lf 138548935098396) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 1004411579695415334) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194345) (lf 1062963870664851468) (lf 16175194345) (lf 16175194345)) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 2214797329) (lf 810733701276532764) (lf 2214797329) (lf 2214797329)) (node (lf 1630405) (lf 105014501277734) (lf 1630405) (lf 1630405)) (node (lf 16175177937) (lf 8707908114877520871436) (lf 16175177937) (lf 16175177937))) (node (node (lf 9731907717) (lf 1080971122617221136) (lf 9731907717) (lf 9731907717)) (node (lf 129753781928076) (lf 138553095848026) (lf 129753781928076) (lf 129753781928076)) (node (lf 1728595) (lf 115461539381308) (lf 1728595) (lf 1728595)) (node (lf 16846315739) (lf 8707691955289546227748) (lf 16846315739) (lf 16846315739))) (node (node (lf 14026940557) (lf 16912449571) (lf 14026940557) (lf 14026940557)) (node (lf 134702591025331) (lf 882810539452432392) (lf 134702591025331) (lf 134702591025331)) (node (lf 942181) (lf 134154378182751) (lf 942181) (lf 942181)) (node (lf 17249050817) (lf 1062963873214988338) (lf 17249050817) (lf 17249050817))) (node (node (lf 6107144219) (lf 119856431841296) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 105013293056020) (lf 138001260109995) (lf 138001260109995)) (node (lf 1621361843598311524) (lf 114358336847880) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3277107) (lf 1044942872669552708) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 98967723868206) (lf 1400995) (lf 1400995)) (node (lf 15638077577) (lf 105014769713194) (lf 15638077577) (lf 15638077577)) (node (lf 16577880243) (lf 801722103706828820) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624369291) (lf 13087014936) (lf 13624369291) (lf 13624369291)) (node (lf 1974447) (lf 819754096281436212) (lf 1974447) (lf 1974447)) (node (lf 1613973) (lf 1004413780731969604) (lf 1613973) (lf 1613973)) (node (lf 114852675792889672658419804) (lf 945870281963618340) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013707411) (lf 864791194952532022) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 1062924286098661384) (lf 65424767508519) (lf 65424767508519)) (node (lf 1892515) (lf 1062977070374420584) (lf 1892515) (lf 1892515)) (node (lf 3260681) (lf 882806688208945208) (lf 3260681) (lf 3260681))) (node (node (lf 51129237069845) (lf 864776894657298456) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723839311901) (lf 1062972117538930708) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943787) (lf 936838891842076684) (lf 16040943787) (lf 16040943787)) (node (lf 3244349) (lf 1044946171204436042) (lf 3244349) (lf 3244349)))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360903) (lf 12080382004) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 945860937054306354) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980549861) (lf 1044916484390223892) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140973575) (lf 1080953531236483100) (lf 1140973575) (lf 1140973575)) (node (lf 133603213615283) (lf 7600923351756606799930) (lf 133603213615283) (lf 133603213615283)) (node (lf 120410684874907) (lf 1098986074036666436) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 7453367402570055188518) (lf 1007735) (lf 1007735))) (node (node (lf 10182836931263069331460) (lf 113262784593998) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 7010591510958326464662) (lf 1004403881369075724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6778560549) (lf 9002641686692668473352) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 1098979471933538360) (lf 3391773) (lf 3391773))) (node (node (lf 88521223348365) (lf 95663954444312) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222010401) (lf 1004411579561197604) (lf 35738222010401) (lf 35738222010401)) (node (lf 1957999) (lf 828739301277106188) (lf 1957999) (lf 1957999)) (lf 3162439))) (node (node (node (lf 10134560903) (lf 1597475) (lf 10134560903) (lf 10134560903)) (node (lf 11745452171) (lf 113262583201856) (lf 11745452171) (lf 11745452171)) (node (lf 12322920488879339945998) (lf 1004411580903374904) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66528306077753) (lf 1098959680724238356) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9346855575561) (lf 12885450816) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 1135039055815114848) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389369885) (lf 122609103241290) (lf 8389369885) (lf 8389369885)) (node (lf 2023647) (lf 828760191998033970) (lf 2023647) (lf 2023647))) (node (node (lf 12282159251) (lf 10939727968) (lf 12282159251) (lf 12282159251)) (node (lf 11511308769138242404404) (lf 122604942491660) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 6912794663) (lf 9002812823478508863496) (lf 6912794663) (lf 6912794663)) (node (lf 3227943) (lf 129756331606076) (lf 3227943) (lf 3227943))) (node (node (lf 1319055) (lf 113256140750872) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 1098968476817285156) (lf 1630403) (lf 1630403)) (node (lf 1974385) (lf 7748515293456293724172) (lf 1974385) (lf 1974385)) (lf 3424599)))) (node (node (node (node (lf 548875) (lf 3195235) (lf 548875) (lf 548875)) (node (lf 6509830161) (lf 8855274910680699322396) (lf 6509830161) (lf 6509830161)) (node (lf 14027382921) (lf 1062972118746890278) (lf 14027382921) (lf 14027382921)) (node (lf 9445818464107210014928) (lf 738671706776043540) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2885787659) (lf 1335320) (lf 2885787659) (lf 2885787659)) (node (lf 61026049777679) (lf 16107110512) (lf 61026049777679) (lf 61026049777679)) (node (lf 12470512453668972421186) (lf 6376095804) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846119099) (lf 90166127984676) (lf 16846119099) (lf 16846119099))) (node (node (lf 7674566190327676371080) (lf 878301994572759086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101716973625493) (lf 1004413776705437704) (lf 101716973625493) (lf 101716973625493)) (node (lf 843843) (lf 1062972121699680338) (lf 843843) (lf 843843)) (node (lf 3187075) (lf 1098976173398655026) (lf 3187075) (lf 3187075))) (node (node (lf 10537361547) (lf 138548129792016) (lf 10537361547) (lf 10537361547)) (node (lf 1126004372998078634) (lf 1004411578487455764) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925227) (lf 8707908112678497615880) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 9003056050843736145988) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 1315106070263537698) (lf 113261375242286) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 6107553867) (lf 1062972119015325738) (lf 6107553867) (lf 6107553867)) (node (lf 2007157) (lf 7231952420594004721684) (lf 2007157) (lf 2007157))) (node (node (lf 15944059559947) (lf 10940022812) (lf 15944059559947) (lf 15944059559947)) (node (lf 1974417) (lf 9297996781644673400884) (lf 1974417) (lf 1974417)) (node (lf 65426781003847) (lf 945863686705791044) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792886373586534460) (lf 1098992669294493732) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14161240211) (lf 927848738104918074) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 666609717040283660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990851) (lf 1099008059235991647) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 936857586492817464) (lf 3293453) (lf 3293453))) (node (node (lf 51129505521685) (lf 12080021528) (lf 51129505521685) (lf 51129505521685)) (node (lf 11658900734477227950108) (lf 860280998322323492) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 9224444023324234301610) (lf 747674507984289804) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408193) (lf 127557308317788) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 819750800901554310) (lf 102266795671606) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315628107) (lf 1044940128856637490) (lf 7315628107) (lf 7315628107)) (node (lf 1135041812513980596) (lf 936856484565254164) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301723143) (lf 11677319203) (lf 5301723143) (lf 5301723143)) (node (lf 8929061901273753084066) (lf 1135009369001033786) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1126021967331868826) (lf 122609506762822) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 909375) (lf 945870282097836070) (lf 909375) (lf 909375))) (node (node (lf 99516339626117) (lf 119857706909782) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 882782499154460684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638241445) (lf 7231790284410349322248) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 114362363183164) (lf 3440927) (lf 3440927))) (node (node (lf 87971467575436) (lf 98962489376792) (lf 87971467575436) (lf 87971467575436)) (node (lf 96718788228421268288241696) (lf 122609506484260) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584210991) (lf 7748461250260765179916) (lf 7584210991) (lf 7584210991)) (lf 3342663))) (node (node (node (lf 13355835527) (lf 13087211555) (lf 13355835527) (lf 13355835527)) (node (lf 15771984011) (lf 131954281152576) (lf 15771984011) (lf 15771984011)) (node (lf 114912858267791) (lf 945860937456959544) (lf 114912858267791) (lf 114912858267791)) (node (lf 13872528070710259417144) (lf 6789167521225479897124) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1224996691971784716) (lf 704579) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33538930286613) (lf 105015709261880) (lf 33538930286613) (lf 33538930286613)) (node (lf 778331) (lf 1062960569982378058) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 114361155158066) (lf 2105473) (lf 2105473))) (node (node (lf 31337759301653) (lf 131954482544752) (lf 31337759301653) (lf 31337759301653)) (node (lf 105565532897460) (lf 1062926485121916940) (lf 105565532897460) (lf 105565532897460)) (node (lf 15638257831) (lf 882780298319200264) (lf 15638257831) (lf 15638257831)) (node (lf 3195179) (lf 936857587298123844) (lf 3195179) (lf 3195179))) (node (node (lf 1269903) (lf 105563585773596) (lf 1269903) (lf 1269903)) (node (lf 1459221259480481796) (lf 1004400584578973734) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13577380161132323242088) (lf 9002893890470824935436) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (node (lf 12953329809) (lf 8855301932278463594524) (lf 12953329809) (lf 12953329809)) (node (lf 1712325) (lf 860288695306485802) (lf 1712325) (lf 1712325)) (node (lf 7986896979) (lf 9002749779680795328532) (lf 7986896979) (lf 7986896979))) (node (node (lf 2885902347) (lf 107214463729688) (lf 2885902347) (lf 2885902347)) (node (lf 11745452199) (lf 810743596881182766) (lf 11745452199) (lf 11745452199)) (node (lf 16309248211) (lf 129749620613180) (lf 16309248211) (lf 16309248211)) (node (lf 68727732084797) (lf 882795693092667428) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3422724115) (lf 107214061436974) (lf 3422724115) (lf 3422724115)) (node (lf 828761849185206420) (lf 945830694914506760) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1892581) (lf 127558314950748) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 114361557811256) (lf 3285391) (lf 3285391))) (node (node (lf 14698111123) (lf 837748701971038224) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026805) (lf 122609506353172) (lf 35738222026805) (lf 35738222026805)) (node (lf 7449960491) (lf 6789068428839538032652) (lf 7449960491) (lf 7449960491)) (node (lf 3522871) (lf 1044949476047650886) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409392645) (lf 3195253) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 131953073193006) (lf 12148056197) (lf 12148056197)) (node (lf 129207314800843) (lf 105015306321970) (lf 129207314800843) (lf 129207314800843)) (node (lf 112434676557187077582389300) (lf 8707691946493453205524) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9731940491) (lf 837759151358033948) (lf 9731940491) (lf 9731940491)) (node (lf 92484965266054652776169490) (lf 9298023803242437673012) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12618104422856248573974) (lf 107758515617860) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153060609606975724) (lf 9003056033251550101540) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 15944596496403) (lf 1080966176089964602) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107957911) (lf 1004392886252634124) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852597349) (lf 630578718649188360) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 909828285973217336) (lf 3522833) (lf 3522833))) (node (node (lf 51131384569877) (lf 13825064984) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 1004403882979688484) (lf 516155) (lf 516155)) (node (lf 13429788193594314408036) (lf 7231889365801174908940) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522881) (lf 1099008065410072684) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 131953610063926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241689613) (lf 1098983324385181746) (lf 6241689613) (lf 6241689613)) (node (lf 7986896951) (lf 936857584076898324) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892722831) (lf 12080021539) (lf 13892722831) (lf 13892722831)) (node (lf 1482805) (lf 1080969471202164800) (lf 1482805) (lf 1482805)) (node (lf 68725987057755) (lf 1044943978019749958) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 936849888971784234) (lf 2105583) (lf 2105583))) (node (node (lf 810733704834072708) (lf 131954482479190) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279136309) (lf 1004413776973873164) (lf 66524279136309) (lf 66524279136309)) (node (lf 16443547813) (lf 6789140484234552836104) (lf 16443547813) (lf 16443547813)) (node (lf 3178789) (lf 1098986069003108412) (lf 3178789) (lf 3178789))) (node (node (lf 270351) (lf 864791188308672536) (lf 270351) (lf 270351)) (node (lf 17248559289) (lf 105014367060004) (lf 17248559289) (lf 17248559289)) (node (lf 16175194343) (lf 882782497342455820) (lf 16175194343) (lf 16175194343)) (lf 3457359))) (node (node (node (lf 7305658333200028598407) (lf 10939924496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1941675) (lf 13825409102) (lf 1941675) (lf 1941675)) (node (lf 8781650092566125297862) (lf 1062954527768805432) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389615675) (lf 936846590034198564) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956877) (lf 1335392) (lf 9731956877) (lf 9731956877)) (node (lf 64325255864341) (lf 860268901815189512) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827023) (lf 122609641062482) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 936856486578520114) (lf 8658067521) (lf 8658067521))) (node (node (lf 84626873552489231146975240) (lf 79171279847440) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1531963) (lf 1099000914021089292) (lf 1531963) (lf 1531963)) (node (lf 16577781927) (lf 1098953083654209544) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 8560199085085080240196) (lf 3326251) (lf 3326251))) (node (node (lf 1826967) (lf 10469769244) (lf 1826967) (lf 1826967)) (node (lf 12027736550504854511682) (lf 122606687060006) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1657395039200706664) (lf 8707773006888699510796) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3178845)))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 9298140883638609985564) (lf 352291) (lf 352291)) (node (lf 1613961) (lf 1004410480452206634) (lf 1613961) (lf 1613961)) (node (lf 16577896691) (lf 8707628896098669903892) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476770955) (lf 113262784528408) (lf 11476770955) (lf 11476770955)) (node (lf 16040452263) (lf 927837187193028654) (lf 16040452263) (lf 16040452263)) (node (lf 2007251) (lf 891820484734795844) (lf 2007251) (lf 2007251)) (node (lf 68727329366109) (lf 936857585150640164) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5570256915) (lf 878307492533633076) (lf 5570256915) (lf 5570256915)) (node (lf 1098979476296204436) (lf 122604674056200) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1876131) (lf 134148203995228) (lf 1876131) (lf 1876131)) (node (lf 3482023) (lf 7305793459875714990136) (lf 3482023) (lf 3482023))) (node (node (lf 8043618171440365453450) (lf 79171280355344) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 122605479362580) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846266603) (lf 6789140486433576091660) (lf 16846266603) (lf 16846266603)) (node (lf 3440955) (lf 1098987168514932806) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 30239724199943) (lf 102266661453876) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053962173398212802) (lf 1004410480989077554) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13724936103172250566708) (lf 909808493555843092) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10537246853) (lf 107212853395484) (lf 10537246853) (lf 10537246853)) (node (lf 102816619602099) (lf 1080962874132398132) (lf 102816619602099) (lf 102816619602099)) (node (lf 67626072694859) (lf 1044957722250641476) (lf 67626072694859) (lf 67626072694859)) (node (lf 140754468897004) (lf 9002812839971183280166) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 83417800140907063963435012) (lf 105564055797824) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802102669463) (lf 1004396184787566604) (lf 135802102669463) (lf 135802102669463)) (node (lf 7315693637) (lf 936825697433911304) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 1062963873617641528) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736280084) (lf 16107044888) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 882795693293994020) (lf 1564859) (lf 1564859)) (node (lf 16175177957) (lf 7231925394598193938444) (lf 16175177957) (lf 16175177957)) (node (lf 3227973) (lf 9003074072938827055186) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (node (lf 10994736881380318601250) (lf 12483035194) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1495254456089526284) (lf 882810542673657912) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 135805928259766) (lf 1062963871201722388) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 13892706439) (lf 12483584058) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864371) (lf 113256140816462) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725718605853) (lf 1098987168514957382) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 8707746001783609655338) (lf 2056431) (lf 2056431))) (node (node (lf 3691192343) (lf 119859854639194) (lf 3691192343) (lf 3691192343)) (node (lf 35737953542169) (lf 945832893937762316) (lf 35737953542169) (lf 35737953542169)) (node (lf 7449944167) (lf 8707628889501600137224) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 1062960569982206012) (lf 3309861) (lf 3309861))) (node (node (lf 188431) (lf 981890277923356696) (lf 188431) (lf 188431)) (node (lf 581699) (lf 1062954526426628132) (lf 581699) (lf 581699)) (node (lf 16040911055) (lf 1062926485121630220) (lf 16040911055) (lf 16040911055)) (lf 3195219))) (node (node (node (lf 1188959098322862084) (lf 107212048089104) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1351821) (lf 16912449622) (lf 1351821) (lf 1351821)) (node (lf 8781650092016033906830) (lf 122608700391484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980599027) (lf 7231952429390097743908) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731940489) (lf 983075) (lf 9731940489) (lf 9731940489)) (node (lf 64324987297813) (lf 1004393985495842824) (lf 64324987297813) (lf 64324987297813)) (node (lf 12987084341976450695200) (lf 127557308317791) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 936857586090164274) (lf 8657969249) (lf 8657969249))) (node (node (lf 10330428900450345598984) (lf 98965710602256) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 67623924949035) (lf 860280997248581652) (lf 67623924949035) (lf 67623924949035)) (node (lf 66528037642343) (lf 882780299929878536) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506479) (lf 1044949475913433156) (lf 3506479) (lf 3506479))) (node (node (lf 2214830105) (lf 6715425576528734748700) (lf 2214830105) (lf 2214830105)) (node (lf 15503843527) (lf 1004413778718703654) (lf 15503843527) (lf 15503843527)) (node (lf 16175194321) (lf 1098992667683880972) (lf 16175194321) (lf 16175194321)) (lf 3375457))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 4362346521) (lf 9297969746852769595420) (lf 4362346521) (lf 4362346521)) (node (lf 13356277897) (lf 122606687322150) (lf 13356277897) (lf 13356277897)) (node (lf 17248952553) (lf 9003074034455920082956) (lf 17248952553) (lf 17248952553))) (node (node (lf 79174032212100) (lf 107212048367632) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 16107044960) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 122609640030268) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315707) (lf 9002839860469435924516) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805715081) (lf 16912769148) (lf 10805715081) (lf 10805715081)) (node (lf 99517816152213) (lf 882780300131205128) (lf 99517816152213) (lf 99517816152213)) (node (lf 827459) (lf 134155385569396) (lf 827459) (lf 827459)) (node (lf 17248952513) (lf 1098992670234017842) (lf 17248952513) (lf 17248952513))) (node (node (lf 3959644179) (lf 9664462864) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109979) (lf 882810540257738772) (lf 138001260109979) (lf 138001260109979)) (node (lf 16175145191) (lf 1062963870396416008) (lf 16175145191) (lf 16175145191)) (node (lf 3309875) (lf 1062957271447470148) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 100067235512366) (lf 1466531) (lf 1466531)) (node (lf 1908873) (lf 122606955757610) (lf 1908873) (lf 1908873)) (node (lf 16846315699) (lf 8707664924895688933396) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 131952334995480) (lf 13624500363) (lf 13624500363)) (node (lf 16174669969) (lf 9297978767246163886132) (lf 16174669969) (lf 16174669969)) (node (lf 2007189) (lf 114362364190788) (lf 2007189) (lf 2007189)) (node (lf 114852675792889672658419772) (lf 114360215896100) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12013723795) (lf 100066497658934) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 1098983321566609416) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990891) (lf 1099005865245966440) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 8560172056890246201400) (lf 3293449) (lf 3293449))) (node (node (lf 33537051025421) (lf 85768349646872) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810909) (lf 1098983322371915796) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846250187) (lf 738667310877016076) (lf 16846250187) (lf 16846250187)) (node (lf 3277117) (lf 1062960569982353482) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 131953475846196) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241738821) (lf 1004418177570586674) (lf 6241738821) (lf 6241738821)) (node (lf 139104664461493) (lf 1062930883168141332) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3154255887) (lf 107212853674012) (lf 3154255887) (lf 3154255887)) (node (lf 133603213631667) (lf 864793389479493690) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407790235) (lf 1098986069003329604) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007727) (lf 882796792604295206) (lf 1007727) (lf 1007727))) (node (node (lf 99516339626131) (lf 113262784675918) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 105012756185100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15906709733) (lf 6051198663690790535176) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 8707908139066776682552) (lf 3490077) (lf 3490077))) (node (node (lf 720662262378037388) (lf 819754091852234776) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 70922862567481) (lf 909832139095752740) (lf 70922862567481) (lf 70922862567481)) (node (lf 7584211051) (lf 7231952416195958210572) (lf 7584211051) (lf 7584211051)) (lf 3211591))) (node (node (node (lf 11208302727) (lf 107214061027363) (lf 11208302727) (lf 11208302727)) (node (lf 15772016811) (lf 12885606464) (lf 15772016811) (lf 15772016811)) (node (lf 114912858300615) (lf 909832140437930040) (lf 114912858300615) (lf 114912858300615)) (node (lf 13872528070710259515496) (lf 9003074038853966594068) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 18143082815497) (lf 13087801408) (lf 18143082815497) (lf 18143082815497)) (node (lf 64324987412517) (lf 138546787582048) (lf 64324987412517) (lf 64324987412517)) (node (lf 12839492374438441861148) (lf 1044946177043005514) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1958111) (lf 936849889508655154) (lf 1958111) (lf 1958111))) (node (node (lf 12282159239) (lf 13087211616) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719541) (lf 1044940126306500620) (lf 106115288719541) (lf 106115288719541)) (node (lf 16040927463) (lf 7231952413996934955016) (lf 16040927463) (lf 16040927463)) (node (lf 3260711) (lf 134154378182716) (lf 3260711) (lf 3260711))) (node (node (lf 1564833) (lf 95667980976156) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 860280998456541222) (lf 1663171) (lf 1663171)) (node (lf 62129856946281) (lf 882782498953134092) (lf 62129856946281) (lf 62129856946281)) (lf 3490135)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 9297996768450533867548) (lf 6510092321) (lf 6510092321)) (node (lf 1908935) (lf 1098983323579875366) (lf 1908935) (lf 1908935)) (node (lf 1990771) (lf 7231862348601457147924) (lf 1990771) (lf 1990771))) (node (node (lf 5033271307) (lf 548888) (lf 5033271307) (lf 5033271307)) (node (lf 11142112669538808283150) (lf 138554572243056) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12470404365078690807826) (lf 14966030396) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9298289549712696230074) (lf 1098968476816998436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1204243) (lf 878304193596047406) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 114362028195848) (lf 134702591025317) (lf 134702591025317)) (node (lf 843811) (lf 1098993770618060882) (lf 843811) (lf 843811)) (node (lf 3195139) (lf 9003056040948131495986) (lf 3195139) (lf 3195139))) (node (node (lf 12550643867) (lf 7084360451406527102992) (lf 12550643867) (lf 12550643867)) (node (lf 1126004372998078618) (lf 909832138022010900) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7449976939) (lf 9003074032256896827400) (lf 7449976939) (lf 7449976939)) (node (lf 3424567) (lf 9003074065242245660740) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3506545) (lf 1409359877) (lf 1409359877)) (node (lf 1315106069256880132) (lf 11677646894) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6107521035) (lf 1098983323848310826) (lf 6107521035) (lf 6107521035)) (node (lf 68727597867123) (lf 936849887495389204) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944059559941) (lf 13087506460) (lf 15944059559941) (lf 15944059559941)) (node (lf 131954281660560) (lf 864790090944610356) (lf 131954281660560) (lf 131954281660560)) (node (lf 47834326425623) (lf 945863680263340100) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067245805) (lf 1062939679261425700) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14161436819) (lf 107214866661434) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 1004384090159480844) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1597603) (lf 1099008066416705644) (lf 1597603) (lf 1597603)) (node (lf 3375377) (lf 891813887463702584) (lf 3375377) (lf 3375377))) (node (node (lf 33537319477261) (lf 12214255640) (lf 33537319477261) (lf 33537319477261)) (node (lf 11658900736126696718364) (lf 860285396368900132) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1941613) (lf 7231871351402665394188) (lf 1941613) (lf 1941613)) (node (lf 3440961) (lf 129756331606108) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981531652258) (lf 105565330604086) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6241738765) (lf 1062954527366152242) (lf 6241738765) (lf 6241738765)) (node (lf 2023543) (lf 882786896999645204) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 11678277678) (lf 5301985295) (lf 5301985295)) (node (lf 8929043885775664726162) (lf 9298239979323086733370) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1126021967331803290) (lf 1004418178912763974) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 115457138689183988937637950) (lf 114360350113830) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537312389) (lf 119859854393430) (lf 10537312389) (lf 10537312389)) (node (lf 1515577) (lf 1004410478438940684) (lf 1515577) (lf 1515577)) (node (lf 16443613413) (lf 936830095480487944) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 945863679390810172) (lf 3473695) (lf 3473695))) (node (node (lf 86321998758028) (lf 1080962874132037656) (lf 86321998758028) (lf 86321998758028)) (node (lf 11806492703664705601568) (lf 945860936114782244) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449731119) (lf 828739303424589836) (lf 7449731119) (lf 7449731119)) (lf 3391821))) (node (node (node (lf 11208417415) (lf 107212047581200) (lf 11208417415) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 12885884992) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405666967695) (lf 1004418177973239864) (lf 131405666967695) (lf 131405666967695)) (node (lf 13872528070710125199416) (lf 936842191987621924) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1224996691971784712) (lf 1597526) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325524332597) (lf 107764958093380) (lf 64325524332597) (lf 64325524332597)) (node (lf 778327) (lf 1062972121162809418) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 97862709379122) (lf 8658067577) (lf 8658067577))) (node (node (lf 18143619751945) (lf 9663873040) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416630964) (lf 1062972117002059788) (lf 12416630964) (lf 12416630964)) (node (lf 16040911047) (lf 114358336585736) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 8707755023276515573828) (lf 3244331) (lf 3244331))) (node (node (lf 1564827) (lf 113260167282716) (lf 1564827) (lf 1564827)) (node (lf 1876165) (lf 860288695038050342) (lf 1876165) (lf 1876165)) (node (lf 1657386792662171752) (lf 936857583540027404) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3440987)))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 105563922071696) (lf 9298023790048298139676) (lf 105563922071696) (lf 105563922071696)) (node (lf 15638077637) (lf 122606955495466) (lf 15638077637) (lf 15638077637)) (node (lf 7986896947) (lf 936839991890591764) (lf 7986896947) (lf 7986896947))) (node (node (lf 5033517067) (lf 107214866432024) (lf 5033517067) (lf 5033517067)) (node (lf 11745452175) (lf 9297969756748374245422) (lf 11745452175) (lf 11745452175)) (node (lf 14698569875) (lf 129757338239036) (lf 14698569875) (lf 14698569875)) (node (lf 68727732019261) (lf 8560172045895129923620) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 5570207763) (lf 1080971124630487086) (lf 5570207763) (lf 5570207763)) (node (lf 1098979476296319140) (lf 1004418174752014344) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1925349) (lf 129749620613212) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 101161244262456) (lf 3293443) (lf 3293443))) (node (node (lf 12550627467) (lf 864770299064221712) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026781) (lf 945860935041040404) (lf 35738222026781) (lf 35738222026781)) (node (lf 8255266859) (lf 666609714691473420) (lf 8255266859) (lf 8255266859)) (node (lf 3277113) (lf 1062963874557165638) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483134469) (lf 3277173) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 11677925422) (lf 15369412773) (lf 15369412773)) (node (lf 120410416439435) (lf 122607492366386) (lf 120410416439435) (lf 120410416439435)) (node (lf 13724936103172250681396) (lf 9002839851673342902292) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10537246859) (lf 878304192388087836) (lf 10537246859) (lf 10537246859)) (node (lf 92487031319406406334308386) (lf 927840485727911988) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1794139) (lf 122608700588100) (lf 1794139) (lf 1794139)) (node (lf 140754468946164) (lf 9003074047650059616292) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 29138736029715) (lf 1080971125435793466) (lf 29138736029715) (lf 29138736029715)) (node (lf 135802102669491) (lf 860278797688422412) (lf 135802102669491) (lf 135802102669491)) (node (lf 7047258181) (lf 7231754255613330292744) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 8707773031077955321912) (lf 3178773) (lf 3178773))) (node (node (lf 51131384569869) (lf 704536) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 105014366797860) (lf 516151) (lf 516151)) (node (lf 139104396091627) (lf 765688908641288204) (lf 139104396091627) (lf 139104396091627)) (node (lf 3547567) (lf 1044950569250947154) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 12214796342) (lf 1400875) (lf 1400875)) (node (lf 7315431437) (lf 1098976173398679602) (lf 7315431437) (lf 7315431437)) (node (lf 7986667575) (lf 909808494763917332) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222795) (lf 12080144436) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286643) (lf 1135012667535917120) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332555816989) (lf 1062958370959122502) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 114360618287146) (lf 2105567) (lf 2105567))) (node (node (lf 1237015) (lf 13087211606) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 114358605307916) (lf 35737953558553) (lf 35737953558553)) (node (lf 15369543845) (lf 7231862342004387381256) (lf 15369543845) (lf 15369543845)) (node (lf 3195173) (lf 114362497417276) (lf 3195173) (lf 3195173))) (node (node (lf 778273) (lf 100063611633688) (lf 778273) (lf 778273)) (node (lf 1153027620231119008) (lf 90166329573412) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175194319) (lf 114358605021196) (lf 16175194319) (lf 16175194319)) (lf 3490127))) (node (node (node (lf 1122313) (lf 13087408144) (lf 1122313) (lf 1122313)) (node (lf 11476967565) (lf 786518) (lf 11476967565) (lf 11476967565)) (node (lf 8191291231262545068174) (lf 1098983324787834936) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8255332443) (lf 801730899799851044) (lf 8255332443) (lf 8255332443))) (node (node (lf 114908697059469) (lf 1597536) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538661720085) (lf 666607518017028104) (lf 33538661720085) (lf 33538661720085)) (node (lf 1585337444088922204) (lf 13959422044) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658034801) (lf 882803389674061874) (lf 8658034801) (lf 8658034801))) (node (node (lf 10330320810210796666888) (lf 79172890460176) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064487979) (lf 860277698713649172) (lf 33539064487979) (lf 33539064487979)) (node (lf 15503777959) (lf 7305793433487435923464) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 8707773037675025088580) (lf 3359023) (lf 3359023))) (node (node (lf 1564815) (lf 131951865233436) (lf 1564815) (lf 1564815)) (node (lf 12027664488512300269574) (lf 882810541465698342) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132507192107241) (lf 114358605283340) (lf 132507192107241) (lf 132507192107241)) (lf 3277149)))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 1134992876326617116) (lf 417827) (lf 417827)) (node (lf 15637979273) (lf 1004411579963850794) (lf 15637979273) (lf 15637979273)) (node (lf 16846332147) (lf 6789203541226405904404) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624254603) (lf 10939449368) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 927837188803641390) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728661) (lf 1004411581708681284) (lf 1728661) (lf 1728661)) (node (lf 68727329366077) (lf 936859784173928484) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5570453523) (lf 98966986031156) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 1044940126038065160) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 134155384815708) (lf 1925351) (lf 1925351)) (node (lf 3383707) (lf 7453367412465659838520) (lf 3383707) (lf 3383707))) (node (node (lf 1286173) (lf 1134986279256850448) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 1044940126843371540) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906726091) (lf 738667308729532428) (lf 15906726091) (lf 15906726091)) (node (lf 3506491) (lf 114362766032970) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 105565196386356) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982089117834) (lf 891817741525762098) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16980549875) (lf 114359141892116) (lf 16980549875) (lf 16980549875))) (node (node (lf 702640716170477700) (lf 981891931620196380) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 100617462112403) (lf 1135006070466150452) (lf 100617462112403) (lf 100617462112403)) (node (lf 104576584825608357357961242) (lf 1062957277017636932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056891) (lf 7231952430489609371686) (lf 1056891) (lf 1056891))) (node (node (lf 10182728842672787832836) (lf 1080969474624847936) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 100617327796375) (lf 860285394758287372) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315693605) (lf 630578720796672008) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 1098992670636671032) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736280076) (lf 983064) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 1004410480049553444) (lf 1564855) (lf 1564855)) (node (lf 16980517101) (lf 801717705660317708) (lf 16980517101) (lf 16980517101)) (node (lf 3260741) (lf 1099008059235991644) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617368583) (lf 3473791) (lf 2617368583) (lf 2617368583)) (node (lf 10994736874783047434250) (lf 131953878499386) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1695823) (lf 882806688410271800) (lf 1695823) (lf 1695823)) (node (lf 66528440393833) (lf 1098992668220751892) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892968591) (lf 13087752250) (lf 13892968591) (lf 13892968591)) (node (lf 33538661834789) (lf 981897974907617358) (lf 33538661834789) (lf 33538661834789)) (node (lf 8389402717) (lf 1099000917913403462) (lf 8389402717) (lf 8389402717)) (node (lf 2056415) (lf 114360618549290) (lf 2056415) (lf 2056415))) (node (node (lf 5838675991) (lf 1135026965952036954) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023605) (lf 1004418175020449804) (lf 66524816023605) (lf 66524816023605)) (node (lf 7986815079) (lf 7231925392399170682888) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 115462680231996) (lf 3326245) (lf 3326245))) (node (node (lf 86441664369572614215221262) (lf 105559559241752) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 1062939679261450276) (lf 614467) (lf 614467)) (node (lf 16040911023) (lf 1098955282677465100) (lf 16040911023) (lf 16040911023)) (lf 3277139))) (node (node (node (lf 1188963496369373188) (lf 89619862126608) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1941669) (lf 14630518874) (lf 1941669) (lf 1941669)) (node (lf 16174948559) (lf 122608834625596) (lf 16174948559) (lf 16174948559)) (node (lf 16980599019) (lf 936849888569131044) (lf 16980599019) (lf 16980599019))) (node (node (lf 114908697043081) (lf 1335416) (lf 114908697043081) (lf 114908697043081)) (node (lf 93091568007182266614972436) (lf 860285394489851912) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1585337444088922144) (lf 127558315802728) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8657969217) (lf 9002902918560800620594) (lf 8657969217) (lf 8657969217))) (node (node (lf 10330428900450345582600) (lf 100065222246416) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 94905178124558541550665754) (lf 860285395295158292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642341) (lf 8707745983091911983112) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522863) (lf 1062963874422947908) (lf 3522863) (lf 3522863))) (node (node (lf 2214830097) (lf 6862999529118679597084) (lf 2214830097) (lf 2214830097)) (node (lf 13893165191) (lf 122609506500646) (lf 13893165191) (lf 13893165191)) (node (lf 132507057856721) (lf 8560235083095773691916) (lf 132507057856721) (lf 132507057856721)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p26493 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x93c0088515047142a631c90a787da42962ab8838a147045483f50a18e7a20e284fc1991fdd427603985770801426e11386830cfa0b4a06bc0db01ae00aa1f6c3db07d90086291802104a14266275870109f5425e1008397212b060c0de5093833203440fc5091840620240de87498f6e1d22847c20f20f51756341838c89ff13ac27f45d38baa174c298508d900221064218840a117422c4d98359135d422e1b1835b149d421e05d81ce9a63421c84581b5036e34c2845cd51036234fa844c56d0b15421e6a58d35036635c2842c0672107010c04350818da61b6c359507f87b600f40a0876f07d941ce83989bea0fb1c0c2df86b4a0f713ac38084fb20420f3a83cc3e70b5614c283bc5230042094a1c7c3bd071d41d60228067010d1dd63d48774a0e729bc1ab8a56a0e300640108086a0df0074043506d80ce094a835c5750ae21baa15cc21f057141a6341838ea0331c0c80c43d78e0a0f5a393c7fb0e4d1f16111856d049d1dde3e28776a0cf031c1494391877a0e426fac3bd0d060e426f9c18f0399379e37786330d51378629b85848cab19544dd45df8bbe176c2984aa5843a023413049c7938e2a946f384491c012a964e38aa5088e37aa559c53707d92a9622689c79bea37cc2298de086a30d444e389d115460d8c55249d186ae0d6c55949c786a227444e3835913953e1e027815493731bc4354488f889e112c7c3488b877a187c311838c8f83087404b82608aaf1fec3e040518aae014411c480f8aaa193239ec7fb0e791dce30385fb0dd51dbe3e1873f8f521cfa3b2c51f0a421a3a38fc5770e3d092637086dd04920a7a32ac2a113560aa44b782ab137a0eec447888b09d61bf4106816109fa19540c7819b1342135c4dc465589d60aa44b7820d055626f437e888b111e0eec15089ab02c213f432a839104e609d439889c109c6268410981cc8e631c1435c46558d061a344e084d51371058610686fd09d617341dc80c706ea1ff44018859105a1d2c3bb88570e6220ac148829301da03bc2f885f304ae158c02d808d005a164c29982610ee61dbc3fd883d0e2e203c3b2800f0a26090c0b0865503be1b3c0c0867107210a462e683b9018e0a42832c6f50799418e27586fd09f91af605d80b70d7a01ac015505384420c4c82950618a7600c4804505f84fa375282ec76b0ea9416e3c08736a0b30f9427a840081430a7c05080df0881415e04b825e8f0321243c0505584420c34829c04f0471414606a810c9d373a6c2a1853f1f1d3a6e74c853b1d35413e8278f7f0a823ed2827c53b0a7a3e02826c12f09310cbe1db832ea0971c8c3dd501f8766407a815c3e509ea40ac5ff5049813e10fa823c191031a10fa822c8590eed410e0f381f70219410627584fd037640fe3ff903d90a21d1281dc7c50fa140e633f867d0a6109461118250a05f027c220471f84461c7a6fdcdfb1efe40bc7b84dfba072112c2248dfaa0733e8422b8df09b03169c220843d004a1a142984d799af2361c2248d80a06f0eec1eb50358a92162a819c6810d7140c60c284c0a05f11442248de288f313d406f8478a05b027c221502b80e61002814c685092a1332813cd791b0e115c69e5025a04a3dfc22a8dfaa04b114c22c8de2a04737dc7d784571ef540863d98805900e201280fc20f07a1407633d818906fd406e1de868b2033174c37541d18c5204bc16741cf839e07840e8501785d2405608a8142846314e411850138aca01841fd5011845e403e03e87570e47212c391500d8f720fb2805c70d0f7108b610c822ca0130864803c2f904651ef63de8821907a2082802c2f920071a7c31d47158e2a20dc31d50018c4e1a341684fff822e050a7fec54305fa08ca7fdc20303be13ec3a588590ff93fe61f08611022e124a7fbc1431feb1d6c39dc8250e753fce0af865102fa19b47f8c743100e21127f7c68109991c661f385ab014e1102388c5350e461c9c3888719106a206c31c850b0b09048e345838c8243048c09081f888f3178423c4fc589ea178423e46bd8386071405b81f902423f1235dc6bb0da21af27e2c223017e00ac0e181c51f893f76113830b1fb93fb627a84788f971fec3e547c590b2209a386c70d0f893fae3e2884910291dae424876a8fbf1c543ef48178ac20fe23e3c711102d1e1638a87848edb1c443e347638ec6212c3b64fe98dee19a23b0c8490ec13f9e3c18fe5907a1dba7f1c5630b093f860788fdf90062b0e416873093c3059c0b2802a93af1a040c884cc8e3f01cc12943cf87660f3a38ec5cd0dfa13b4063820d09fa1ff4401871f0e3a1fac398882b098203b422885f093ab0c0c09282ce86a30d444eb836106aa27524ebc35115860d4c4f0435186be0d441ae89d69fbb049431182ce9fb7078c0f581cc9fb33f64792844b1e693f6622784551e3d3f5e0c6819108853f5636b86d507ca0f9c23e4fd39fa63cdc22b8f1e9fa711442258f289fa307940f681cc9f9f3d1417c8e809bb7376c6ee8fcd88aa3da26edc45708a6376a117c219045d3f2e7e68fcf1f953f1e7e38fd105ae0bac73a4fd19dda0b647454fcf9f9e3a3c16c8ef29f9b3f3417782d705d639e27e7c2dd05e639ca7e5cfcb1f9b3f3417182f91ce13f3674382df1dd13f2e73d8ee505ce3c6a7e4c35d06be22aa7e3cee71cfe0b7c78a4fc580de07e27e1c20f0799) (q (ReplayFast.packedGroup 6 0x13fa8a9c2631be944a60c19128a2a3062c0c6802aa2530e7c894514f832207323a6cac30e99453611d834a8fa71fb43e9514b904e17c28a4c18f1be9451e0c58149039545160559022a28743c41e8471d831219ec38e51418da61b6c35c513f8d061ae289ec6f50732442289dc5bf206544e621691378b9e1192312c6250dd537ce1098df2a26b1f1c3ab5023818e173481150fb874a43ea397c72f01d944ce5619130a21f0e7c8875131818e03b2897c6e3053d44b612b8290a257060c894c6750701449e37a83cf0d56449641b87aca1ab43542f8512389fe42e40be50c58dfa431484e51078dfe441a890c1db2211447e3af87c2a23b19ec21684c0a237099c2d6511993c20d2a83dc20120f5445e34684d0a22b16f429840b9817202d401551138cae44460b184b4a21f060c27182030ffe40f405881bea1c3172c870510d818e4422885c049017d44261e790eb01d9441e8779105a1b217c242ac6ab0e931d2442a507b89c641ea881c189098144060338250a1ff15b412850fd82be05f287dc6f5079d43e60c884cea1ef07b408650f58ce61302872c20321c943ce1e790f18f661b0e40284fe8beb066c34684ce8bdf17d436185eea1df0804876c6ff079d43ae39987b2a1d31c041e750e7808a08e2872d09d207e06fa871c8050ef94386064846481df2b0c07750df837e437681f84faa1b71a0426750d98f6a20c286bcac3100613fa86ad0cd09fd434e3a187b2a1a3030407750cf89f64336402882e8e5f1f4439750cb8b9e0a4a864c44b1d25431e27d90c58d56430e41b87fea18342747ef80eea17f0f343d9880509f542be3ba8750a127013c839c54d0471419e40587fca0cb1c6c3fe505780c601940fc50418e2e1d3a818c5470b153f867f0909ca04b077c408502381da17c439a8830a033006c04350178a8242a2808c547211140362eb860ca01319cc41e50058de63ff627184fa9ff71e844044fc3825e18a41684161877a058235ec0490d7936062a0900c956713ac7fd471d89a61c72447c203208102861f380a090c700c480848618a86401242fd025204521761de90ae90b713cc849485988a2223a42bc0331565214633f9018909f0ee4833484ba11641ca424c3b320c9210e2cc9056907b13b4818481787ba205a416c03b1ff9201e2a190088463086411847fb87ce36023f8c03d202d0ad610f82b48457086411543d187660f4212ec21d04b9098610e826084bf087412f43f587ba0fd21fdc3dd07f50cc61db83308487086c121424184360902149c3b905250a3e1dc828e865b0edc196425b843a096a119c21904650aee10f82ba856f087c15b47b787663f0a1e6c3b307990f2e1d983ca87930ecc1e4449187c212421fbc3dd07ed0fe61ee83f8891b0f84246448f87c2123a260c4ed0981119627884648e971edc3a547b58f6e1ed23d0c7b70f411e563db87948eff1edc3bf47358f6e1cd20efc80703bd1d1e40387468faf201c3eb47a9900e1fc2399c8070e651d0e4038742801f1ea4007475f8f521d7a394c7a90e511e263d487888e2f1fec38b472d8ff61cb2415c82d10551f5641687d48ef720b43bd478b90861e2a3f2c8430fc920de428884e8fdb21443f647cf90a21f3a3cdc8510f35202e42c880a8e37216438d47eb90b21faa3f1c8590fc51f4642c87d08f3321643cc478d90b21e32412c825106d1fde41287f68f4f20943d34797904a1e5a3d2c83d0f491cae41e872a8ba3212c2e8475390921d4a385c8490e151f6e42487da8d9f217c367482390c61b3a409c85b0d9d204643086ce901b2174367480b90ae1b3a2e8c8230ba1144e40685128ea7202c28947519026144a3a7c8110a25077e3a881de8e9b1d3c0ef474b8ea6077a3a2c74d03bd1c6e3a581de801f1c6c00747178e2e003a389c713001d1c3e387800e8e171c2c00744fd840613ac27e87ff10a21d140c181bd109e19d435487fd10b21e64174837ea00f086429d900686ff0ed41bf4381876a0e0225fc4ed097d12ce27784b2896313bc25844b589de12d2249c3e1092513ee27584fa89ef13ac27b44f989d613e284fc4f3213d426610790988bab0ef42ea4fef89e63fba1ebc3bb07ad41b6111906ca0f3089483c5069877a41a284ec20d20c5407e380901e8f8316643e0424981b60922823c3e7208d41261f39048a09b18a4826502d87ce40b2800c227200140761da901ca05f0f9c817501387ba404a814c4f32051048e1de8122853f0f0414f4239844208e223ec4f508f9132627984c8888b0f9c222443f87ce10fa21ec3e70879275611389d488ef13d423b447589ea11d223dc4f508f50d1e1df834686970efc1a5434d877e0d321c9c3bd07250e361de838c87170ef41c542538446094a127c223049d095611182548597089c16542cf844e0b3a24cc3e909310936111824c868b0efc1a24349877e0d22169c22705a50b3611382cc85a3089c168426f844a09ba200c3e5080111061f3844088870f9c22144d189e61342266c4f30999132e27984ca899f13cc2674fd787ce3f5a83bc3e5213914be2979076a0a715548294051844201420e8c22703a142f608a82b920b6050a85dc179217320043a0c8430e8142de01e83eca16b050c3b783eca16715242c585210c9942c63c987e7900e1f9a3c7c8430f1d42be131838aa15b063c0e350ab849a) (ReplayFast.packedGroup 6 0xb4c18582d5060a00540878023173e31cc119875d0e7a050c0a08457033e05cc5b380bf163e03fc67d4b19963232e490dcbdb1a42478c58f921b08ae2d9a90dd21b0892339a04ec09d04dd486e5fb8cd500ba00fc5fb8cd5077e0f04127921b0f9a1d7c11982df1921486e28f855b205e482622f83f89633482458c9219a3c62c1258ccb191647478c5914b19a3c6114c58c521788be205a90ac75f045d48265fb92091936484e5e09211807e456c1175209a4122eec907cbdd08a62f52397c03308ae112439752098ac201741ee8bf70dd207dc1d88031223e2bbc65f822f24121d743ab8c190e4e1f1c906807d0b0611f407185e50906329a88fc03107ba447c42b472f8ac201743aa875d0eae1c3439387c7102e01fc03e8583040a03242f3872ea41b0ef41e0920b8b56029c13752098ac2017410f8593045e1d543ae87570e1a1d4c39387c7102e0fec30d86190c2e01fc2c185850b9646dc37b87e71021481e89a8582a40b164c3a94c3186da30c2361d1ab0d861e4a634c41518d147963ef87c898d30efc1dd884b06e231a2816c4f1019e077a607c07f18171c8c3ab822e980b1c5c3ae4bf7877e0f042bb807304a92fce1df83c10f892de601d82f102e6479259bc59f20590b6616c8b79166e12945fb4beb803602fa59bcc0508a6115459b4be788ce1c625d4d15b04650fd62b083f485b330145f38ba90432302c607882d17ce2ea45f5803b05b20b545f9875c98172f9c5d4803b05b20b542518bf70a8a302a5f9c73d17e5302e119875d0e7a2fac5f9cbf3028530060d88142966f2cdc1408c0a97e706d45f94beb822e04546008beb24070ef41df9201825e18a416951ff8b3e170a8fec8210b69000e001800504c23f9c15d477f8efe208a5f3c27d17cd47ee0a090a10c712f9e8fd8b79166e079c0f7827f04e22fcc0e38be7036247f45f98c0b05b21b841de86d9077628241bb8beb0612303c35a869f142d47f65f982d90dc20ef436c89eb06ee0e645f589fb06121ad28fdc2d90dc20ef436c8313060e303c5f58bf304fe09c460586b517ce47e634f837714c547de31182cc955b0e5c55651f386ee47be2c98aa4a3db0ddc15d472b8e561d628f5c3bf07760db2858d0b1237547a650089ff0732281a8f2c1411fea08c28d8c56100ba0fea6f0c03b23e130262b08de0954f00fc8d843698c36047c24842d9877e0da416c8beb23ca28ea16ccc0917520b641b48bf3077e0eec55183bd15421b8436c837707322f9c55382750d7130261b483bd077e47d45f58c0923d62a841388bf306ee2f9a604d1f517d601445fb91f306d20efc1dd8c0f18122de48f7803d23da2a8c30982b90f0e1e0439e8833028218e41b191e8a3eb0ef41df82cd0596146400a8238a3db47941748bea9813303c1de83bf0776461460491ed17d547ce8fa8c0f0a8615048f951f5a3ea01445fb853d04fe302a8facba90a8a128c5fb51f3975201445fb51f182821cec3ad8232a3df0ef41df810f022a0b2c5f5515d90761d7c11949d181c645721b4c3bf07760da44e84befa16212d24e8d1ef07762fbc4e889ac9813303c1df83bb009e08e42a68c0914920dac3328bee85b347945f583bf07760b648f451efa3ca2fac8f78ba905be2fca8f7d1e517d60efc1dd91eb181e47b616e91e8a3d747945f583bf0776414c5bc82db23d30dac5f751e7808a155411c51e5877a0efc16682cb230a1464311801516f208e460782fd1751478e1df83c123c3019c12651df8b9a17c28eec3a31091476e1da8675101547663c687aaa2131bfc1059108a23f447c11746258c4e18928ebc6750d5547567178f3f05fa39fa8e9c03b045544de0679136a30f0834064918709fd474610881cca39f057c37c91cd8412472e0bc8741100213fa8e4c19b0d1a1332861c6f32185471e87583d0a38b060c33a837ea387196c1a651c189a610b47cf51bf841a457a8dec20d09fd46ee32b8163066146e627181bea36f057c32884b2a36b1d7c3a851b3856218b418d51b18a8a0fb242ac39f10a946be3ca8808a35b278401582bf069146ae1ad815d0ca60cc28d4c673218d469e104817ca34b19443344fa7938e21647b984571f4d04a6096812903f1287626f84e109a628728d1c4df09c226a28d0c6f922470824891519f840e0e8c37a835d0799459606e85d722c946760c78390a337178406f847aa2ff058c8bf519985aa46147e551978f361eb2874c20f21d1440e33d9102a32b07fc37880b122b1452e405914aa00b02c40ff900523273f7c0765153831e454a3a6c74d01d94196275815f20ca13fa8c8c74102e9463e2a7864ca31b016c121518b840640128c4c6730d55400636d90010691461e23287d58faa200a8c2c1250595430e27d90c30d512a7e06480c7153d460e24c84aaa18f1bcc863518187d20f9c265517f8cae0cba8bec01d02a921560c1867510aa06fa8bdc7410e89410602d8563208113f627184fca2eb073c7e881cd22ea04328bcc6e10d7145de26a9098a2eb010c0419150a2e71a2c1358390a0af010c82b802aa2e3010c8b7d057010d45b686184faa27f16fc89f516b8f5e0f428b4c4a90d75459e3f288008e5f1cbc232516587fe11ea3f6c7ed0ffd458e1e781bf22c31d1c3d9515f819203b28aec5e5055d456e88f83eca2b316cc8115157809e08e28aac7e30ffa))) (q (q (ReplayFast.packedGroup 6 0x1d6c3ed873d104a12442498fff028218e431d865102be19cc26e818503fa1bbc3368ff3108a016c3d481df0e16024c2604c2f85aa0bf48fb4c2998f200ec9018cad04661d7439e8fff182b06d46594c138c22400a58fc3bd077e3f7491091850c1e0b5458f8b4b045a1d6c4128c79198a0a044308cbe964f0e6431a4b1f877e0ef48c282d519f516061de83bf0b0200fc58f8b2723092fce3328638963f160458f8b2b007e0ef41df8bf3174e188c1668b2785aa2c9a5f9d203172e00fc1ed82550ac6086c1de83bf078218445f982d505960b34011852704de2df46c087530b262fde1408ba0963f160458f8bf3807e2c9e8ad8230963f160401f82550ac6480c1de83bf07820b5417e82cb059a043c011860f0a4e188c1378b71185e343c11783db04aa086c3aa87db0ea6124c2c98599096e34ac59b8cf08b030ac41de83bf0b020b548c291f705fa2e1a2c0d203195a0f845a582550ac6086c1de83bf078216041659185059a043c0118b870c1e149c01d826f046230643aa87db0ea6124c2c98599096e32fc59b8ca08b03160411645a18ac6160a2c0cb4b0b020a0465f409d877a0f042d0809c8b0309542b187570f8e1d6c4128b4b194e2c7c2c085e5020a2c6258fc3bf07762c7c66283052116317258fd203195a18444308c7896330f041dd82ae9603164c2c88c29241a339a57fcb3b241a2d4a57ac5610b05268e1df83bb06e10b661bb8c1884ab0b645f982548f0f045c1de83bf24060b4c3118d0e8917412c1f643fb811a023c60c920d194109e601983ed209601f212acc6905b2095455489a304f2478c5fb8223077e0f04126824f2156489402a801b0a2a147c2ad83fb160a2c0457f905516322bd4593803d18990fee1de83c1077e093c28f824d003609bc11190ab05aa156c28a8055244a2aa413c8bf707f6326c62e8c3918320f7482a8b19043e2e1c6628c79022a184c1bb848b05763284904878687f70f041df824f0a3e093400d855b0a42007402a9225044642ac55489a304f22fdc01983fb187e313460a861b1826318c58f8c6c98270f041df824f0a3e093400d855b0a42007402a8bf71632336c6878b1f98261b840f783f908be110458f4c15843e0f6c1de83c1077e093c28f824d003609bc11190ab05aa156c02a8bf707da1ee438687810ea6305458c8ba7185e326408a91ec982b0ef41e0826f18c630541fc859908be11046334c738f961d3a626cc3f077e0eec1b88c438c5a0c6261fc21f07b60ef41e0826f061a414c6318c1518ee316430983770916319c220845f102e304e3868bb38f720fb25cfc7150f91122e2cc90af0f810fee0198bf707b60ef41e083bf049e147c126801b04de156c290801d00aa489413c86e103de30fc609821d07da1ee438683f907f6117c2208c430b32025c3a9870b0916311458fc4cf09312aa61df83bb1095268e4d1827f1a41268e65c84531a2109e64d18cb90a8214f46938d2116322aa413c8c289633088c1df83c1061e42aa554c9a3197215046938bf719aa478c58f80330a0a31cc58c921d189a2aa46484b1998e62c7c16a8309062631346488b9f06ee05cc08a82bb0f0e1c9c90d49a3a3c6088c1de81e703de0efc1e085330a6e14d465f8cc5160a093412790ab20a64894141801b0a3e0c3c5c38c391696071c1378c5d18f205cc0d88c1906ee268a554c2d7155109566348255163214e429b8bba963332e42a28bda84ab31a416c8b19176609548f1911ea4331e3c3a2511f97ee335465c8b1f00ba00fc1df83c1049a093c912801b0a3e156c62683bd078209bc614823319221d541bb876b0e1a1f041fc8ce708be11024e8c51f0b85095616c8c6917662c6412a89d1163233ec5d949d185b231a44e89219046527463ab87c705b22fdc6348c9b0ac216141df83bb0cca0dc462e425585b231a45d9911f13a22c6467d8c69198a153c32482d917ee31a464d8561043216bc1df83c1045a1d543ae87570ed61c9c3e385850b06179437b85c30a3e167c2d082551942306402a806710862c142e680310eee01f290cc031243148861de83bf243f0494169521382be46947f8cff102f11dde8ef8777109d2ece1df83bb10960dc45d9511fa23e0efc1dd83512425486e02e807ea23f48445d74aa9877a0efc1dd837715522a841ac8a48975f0efc1dd835106da3172591c5270c992c6616a921d16322eec61c82df18f12c6690882d5243a2ebc58c91eb17652c6616b8bb693a32c644e882d5243a2c8c88f8bdb05ce313288fc2d5243a0efc1dd911f175e0b74909c36b1765447e16a921d17ee0efc1e082e7243e30fa591cbbb05ce30e24e8cbf707820eec5918c9b19722eec2b091e3160a017401882330eba1d5c39387c700fa27442c14b2396322fdc91092132436489c5ee911f1645489e90d85610c26087c1ed83bd077e0f0467d91e315f20174126824f0036147c1378bad0b2611243a78bc724131f2c9048440a44348849128c4ca4434884912c3bd077e0f04913824c99f700fc5d44b19877a0efc1e08b1919f648849129227803a0b4c290824ea44b0efc1e0824ca44701740b9807ea4432fdc1df83c1187230fc5d7921f989e093401f806715fe1cbc117521d877a0efc1e082cd0596148400e8254a3ef0ef41df8cc523ee30e267dc3bd077e32e45ed8d271a42313401f8623059a) (ReplayFast.packedGroup 6 0x1a9a66dc4f318c533561a6836e9967428431d4c998c921ada645cc63095532161018c77989a13ea5b4c4f309ea41246248b6908ae3492636c701041e450a634c6fd213a313686685f298171bfc1e54c099816020240cc82510312dd617b8bda86272da429b8b4906262cbc01e83ed0f861cfc5ba8b65036a050c17b8c4c96eb13cc0878117022a2d7c5a0862909310c4e1898b69169214dc0f481f1094e127c5b281cd16ea2d7c350861118120fb43df88250c760be41718b351682319e0928f86981300fc626431396d22d2429b81f50dae07a43728313007e00f459a8b2f18ce0c1c5a290370692212a189c2d516d22d2429b8c69168a0fb43e187bb0e7e1d7c3e3823318122cd43328b7506260c245978b41022a050c0da8b6498d30b545a4853718ce2ea459a4c6785aa0c341878301165e2dd45a0803d17ef184c08a83ed0f721f0c3df87810e7e2fda631c3e9209931561548372989b09fc59a4b5196a241dc59c4c4989e613d4622c59f0879302629b84f518122d4483b8fe316711ab637986ac987f139405881ff0de20e948909162986b1a340cd83909863186433a82ba985311fc23d4c25a11a19a260ad05b0575304e0f090f697c70aec7f391ee97ab3ffc24987db0e6d2f3e371860c978347942464ba785f606c47ff4b998d0213225c9c2f703623fdc1194b8f8b3e11025c2c5ab088504761f0811d01161c2a5bfc56100ba0fe25bec2fb182606c441c873d1ffd2d6e199825296571a0c35a4aa38ac6463254dc5610b09280619982ce93fb1b6c36987518c8e1ad21b6c037006234da0a2c269032e0e2a001c0030a0a08b43aa876b0f020512001c2b700061e143ad822a828b0adc15a85110016098204ecae9012e2f0401f8545028a027459f8b2b168e0b9408a82330eba1cf45ad8142813b280404e82df05ca2e1204eca010a8a00fc04e8b85046604543aa875d0fb61cf40a1849d190a2f3c645409d9402151401f8255077e0eec11987550eba1f6c39e809d13fa0c843a8811502860db45ea4751877a2a8a04ec03f0a8a08cc3ae873d0eaa1dac3af8a010ea202745be83770f822e3c37081ef093a133459b8b988ea319243c083db07820eec08a8143036a1274684861b05760ae41bb839f072e30943a88a9a9403151401f8b7f186a0bdc119875d0e7a28045f149fd83ce07bc4fe41458a8a00fc0f381ef06362e4c6148ba7186a08cc3ae873d028a27f60e589fc828b30d45bf8145140306d4624414596fe079c0f783bb028a30540e58a00982b0efc1dd835718612e9e2a2803f182a2e9c64c811504661d7439e8143036a346a60ac3bd182a2e14551c09d15462df260ac6130a8a00fc12a83bf0776045460a82330eaa1e0415c832106da316260ac1150c26151401f8c15046530a65c98545007e2cfc5958b4716e204541198613182b1d543ae875b0f021cf45fbc82505761fc41cf863a97c7050c08b849d18892f762a28bdb807e08ca5eac49d18da31c45e7c4db16ed2f1e37d83cd17432c7c3344b9397262dfc17e8c5497332e642298ba097832ba404b8b4b187209545c38bc10642268c62e4bc1822a0b9401d8281197e09cc29f8c79183208cc1bb87550f020ad25dbc5430c2608cc15c87810ea92eb62248b6a972f08048b14b9385ce0b945d34b77823e186c2494b61a05a20423a8c25504360ef41e0823f047a1d44385858d011209ba598c00b05750276906809d171e11245d04b1f8f6a211a565cacb159a135c5074aa386ee28f23c4c2bb0f121d42550c7810f45017e10d809100be003a4fec3bd077e0eec5508aa3072e27f22c0c0c7041644f204bc581012e2ba65dd8b310502483a283c105017d104e3858736812f47d42098ae90f0e025c9018507163e09f45954b1f85aa2c7c13e803d168e304c41c873d1ffe2d6e0da8b60963f09f45ad441395da104a57cc17320fd2bb61de83bf0c460c241664ae984fe09f45b547a98ec209023c3c3bd077e0c1c8c240978b02025c2a08bbb0a0f09f45a540978b02480c1de83bf0f0e141c31182d3059a0c24185810f179e025c5bb450797c6104e13e8b70812f00f429b853d0a0a141c12a821b077a0efc31182cd05aa0c245db8bdb16622f7404e8bad0f521cdc3ed8493096e2cdc5e380970e16016c0308af908262f023d4c143036a2f523c3c2b1177647dc1848cc48b030ac42c085450a8647dc66282d5061631e45c3803b0f0e474c3ae873d182a050a2c0cb1f185200fc2c08ae916561ea45768b708f532c7c3d44ae997262ba2576cc2f15d92e4e01f822924060efc1dd89a3172618b417e82330eba1cf45cb819f1ffe31b418e8350972f18b411483bd077e2e0418e82ca972700fc576caed17512e0600a8023017d2bb61de83bf05aa0bc4166862318ed2ba65748b81007e0efc1dd836b05aa2ea2574d203172e00fc5c282eb04661d6c4128ae9174e18444308bf695d30ef41df862305a6008c00a80bf03ce07bc0e54581955216023c3c10f0f0d1ea6316920309551606614803f163e16049018aed15d22d6c5958b430f5230bc5b84aed972600fc90183bd077e268c5768c6d022e1ea463b8623059a0b541198c590eba1cf40a181b518e11ea617e87a8972704145c94c2f877a0efc3118305059930a658f82b1170e30bc61447a98466184408b83e104aa086c1d887550eba)) (q (ReplayFast.packedGroup 6 0x13a42af850b006614041f687b90fb60ba42878cdb17e6124425a87e90e9612ec687450f89ea1c42286c0330a020fb43dc850d0a1e015c385809101263e1c2568c168cc715842b181711a3600cc575855f0a02142c286850f09d213d42538b7b093a0fb46878bf30f72045c3ed8491092612e425d8f87095a198c0b7816b096a1fa43a580570e1602445f446638ac6158424e8bf31a1e142c2538b7b022e05c468d80330a020fb43dc87db092612ec24887c30e521cfc575855f09d204fc040c08100fe07fc02c80570e8a12d2198c0cb0af60bcc17a8c0282e315ec19684050ac2158c0b884a3182105c6065856105f631fa065c5610ac615ec0658d1b083a429c0b8832d894a2b820b8c02f0ac2158c0658d1b09362fcc2b185610196346c2028c7f02e230442808d0f04a706d435087ee82e3032c2518d1a8197319401e85610ac605c41a78aeb0abe1404285850d0a1e156c27484f5065a30441f687b90f861f6c39f825320ee41642088055214e0cc45f68cdb060a2fcc08b8493092241fc0a1870b030a057c25a816f156e032c3a2425398ca00f428081710ac2158c1968c1107da1ee43c0834f0abe142c2ad8bfb0cc641b485383311882188c18282cf003a094a198c03d07da1ee43ed8781022a41fc15c816b06621e4c24e87e717e612d42484663863e0ccc620811505710cb6632803d17522f142b0856302e2157c2ae85010a16156c8548663065a2fec204902a865b00f41f687bf104a18ec854834f15d613a427a90770d2a20343c78af118820cb4180833314752bc601e83ed0f721e0408a82b9235641fa34ac4f520ee1a5463f4aeb89ea2bc483b8aea975314045d44c658a0215ec36b8cfb1789300e36b8bc497eb2fec57cc06716b520e663f907717e91c46620907717d905c62b1856117e22be466d8171214e1c440178bf3022e20e25f9c4f5180641dc66747118e222bf62bd904a8e2315ec3888c6515c11c462b1856117e230443328171214e00bc0b9883900121c4403f41718ac615845f885010a1631945bd8afd02e23044332841d2152346a0b8caf919b615842088ccf18ca2dec57e81170ac62fc428584a31a3605c43aa875d0fb61cf4249814309b6343a0b8ccdb0ac210446678afd022e2bc42af85010a16143428784e907da41fc3dc87c302e205b43ed873f092612440a184b5030a1fa43a580cd156e0c241198bc4956f13d455b84d71a1d2c2e2aa830921cd2bf601e841d1a352be62b1856117e2156c0fa86e5069231945bd8afd17f62be4017906d16152be62b1856117e231945bd8afd17f607d437283490ab641b46328b7b0ac2158c5f88afd18820454853883982e615842b185010a162be40a08d1b0e7a128c41c8bf318212bf62b1850109ea41dc2088bed15fa101408a817320fe346a853c4f5161641dc57e4c65894e3192850c4f309ea11248248f8698cb15ec09986d7178a158c2b08bf10a02142c6088665094a346c01f90a897e313d4632907717e12d4627a8b5086270a045708b8d062612945a750558c7600fc8534bc589ea2f12825c4a715c12e9639487cc972b0c4c5a74b8b86660b32597c4f50c0a2eca570cb8d165e2b841408ba495c32e345978ae1172a10542248b8a972313cc27a809f08892b865708b909fc3412c3e14bb3820a120a5a4c20d1fc12b2e10e853324091b5e36f86d704fe1ae413f8b8d159609f45b28b6f0d462d22565cbb3171a013c36f81e903e213cc13e827116ca0e4459e81cd16922b2c1bb8b411a5f049418382d10a3208e25f0c35d02f2434c1e64bb3971a09f45974b8d971a31245f08bb308b22e725f0cbe117652fa660f907717d130b62538c1097c3129422b8459196d2ece3d08ba5176614dc29a90f719852ece3d08b8d174a41545f0849f1a1a12b461690af015613cc27a843d0b1a34bc6618039176608748504d2f895a346461686df0dae07a40f884f320a6014469786b3060e0e4464b81cd18a20ddc3508acaa1ef12a469750af89ea158c2b08d10a157008c0aa50a187c21dac3a98aa50c3618441ba8c5116d234ba845c05b10c5416e8da8fdca0ab2e3482a84ad045212ba82acc491719412e29c9214a00704940aa4fff8f020ada7fbc37717c53fce2b1805b04813f7629c822e9a23336483b8c0c979309fc5e44bc58ac615845d5cbab20ee2f1265ec20f0e020f448109098971b344465e4b7b89ea158c2b08b7b20ee2e32692c70f0eda2dfa688c4a51a2211546924f8789ea158c2b08bfd20ee3322692c44f1949346e27a85630ac2337e5fc9077193d304627a8c1120ee337a68ac12505a1344667284a5089632da687c4f50ac61584603907719a533fe27a9077180e103402d8b1c99d343342f84cbd973a113c5c84c3189722dda5b4c623024a0c2c1684ae189e613d48244adf908220323f9c0610aca0fe23f7c61119663ffa3d0c7a1197a2da467484471a291e8620a8cfe8c734234336405f8c261cfc2a083db05d21fc408a863b0c7207f40c28c3105760ae426e84bf073e05743f787f30f1e1e843a591ab00be44aa0b1c4e909e613d45708adf02c646dc06687458fca1d12684c15f04121bcc85d84fa99e30d848e7471580d241622d5c7150f7d12be0558284895b13cc27a80a70b561112231c62305a1118625784ad08c6118481240cd819603343854ce7a24a) (ReplayFast.packedGroup 6 0x1eda3a2c47f22c91ca627989d68e4b15842b18eca8e2b1c54392893b072e2322392c399074a22d238ac92b12860e7c45c4711811a164c12f46e5842245d234ac5670ad21baa331c4e3218918a6329832e8b33098c61a455f832213322aac1eb03c60722036c06d03f114be10880d303f1143e31282d08a1b081c0bc44e989ae13ea25dc89f114214c2245c48b08a612c62248f5a89173d442268f4a84f70e541cb8a0484cb17642984253818e464c84e41f5842640da0f4c185034906b610181bc834b080c0df41718df246920a0c613057104de37c820922aa46da098c6230c99017e09b84a300be2efc29c8afd007608bc3ae873d00761274658811718fa0bdc0a181b5196d017e251857b0dae04cc09b849d02e2017c658811702622c2401781a518c205cc91187250e7605041768c7c834b1b5c18781f500962d3c09981e903e231f40e381b113d20b841b78333187904de0d68137034a017c29b83dd0af609ec11486d7007a045c12983ed0f721f0c39f8265161612c2132cb0304ca2bca13dc1ad026e069457e8537007a045c1f687c30e7e1d7c13d8bb9166a09961768c0084a700cc02f85370916488a0d6c57b04ca129c570803d00be14dc1f687c30ebe1cfc3dc8137034a05c41ee8253096208a40d68bda8963045c01e84b1166a2ee40d68c0089631e04040827f04e212c461b8c97182e186c56544b1822e00f4258861b05c20aec0a1837703622cf2258cb4108ae3142132c137034a14dc36f81f10af62d145c68035022e0fb43e1873f04ca2ed42aa8c5b0362050c16a82e1047230cc00a862305a209c41c842658af606945a28b8d006a14dc09b81171726316a09bc1a50a6e12740b8857b16be2e3401a83ed0f721f0c3b5875f04ca04dc6374331a34a1f8c41f41378af62e3429b849d026e2f4c5ba8c86826f0c3c09b827f04e2311c6868c8723e6308a132c57b171a00d402f853707da1f0c3af87290e7e00d49118b1704f62f4c8f38b0b05aa321c62381b12029069629b849d034a2bf401e83ed0f861d7c132827d17a609ee178823284cb069457e803d0a6e0fb43e1875f02e21274637827d17a608cc16a82e5026e311a0fac555061e08e20d2c57b034a129c570803d0a6e0fb43e1875f0e7e045c0b8827d03ea094e182813683eb06b40a1823317b206d45dc41ad835a2ec417b8c36835b0b941708bb8826f1b7c0f8862306660b3c166801d026d032e02080ca834b09f402f85370af6129c570803d07da1f0c394875f045e2ed45e6842324462bea0b8cc0702e22fe427984f5088e2ff46249049181a116459c4171882a2ffa0b7c219105a41744214137849a0a541c84131844212140fa81f10dca011403381371616479c63e8349187a04c416a852f049a186c015826504fa09fc60e8b4f1fee330a09fc02f2445017e02f8533096205bc13f855e80bf0cc4853857b02de157c36b802f09ea017c09f8c1109362fcc0b89077180e058c25d417199a631fc0b1c2fb04a504fe251805f89ea017c83b840917fd017e28683db0662429c42b87bf104a1f0c3dc857b02de157c36b802f027e334c608873f0f0214341ed827b02662bac27484f309560fa4242904d02e2143c10f82e90fe242a483f863b057206940d6805f09c6058a09fcbfb0a1a0f6c19890a710ae1f0c39f87b90af605bc2af86d7005e02042aa849d17e6334c09f817317e20c3c11c80130b320dbc199850e8b331f6c27984f5043e186c618875319921634222413f84f604fc0da84ba8abf13d45d544b189ea34420b7c57b09622b840b7849f17e505be2bd84b1171a2d4419890a7006214e410c808107c2157c60886110b32416c2c68b9102de33222ccc4b10af62e345a884f520ee0a042af8c110c220f842bd84b1171a2d4419890a7006214e410c8081181a416c2c6859117222ff22afc3e1096215ec570855f095214322afc331214e00c47f088568a1b13d466f44b184f60cc485380310a7213d428682330eaa1d743ad87810fb61cf42ab882516f247c40a1855f17e205ac83b85990a1e18a45f9866309622edc24e8c108cc723b442b849b193d12c685884b08c53186c15c84912376195c5f7459989ea41dc19890a719b60ccc5f9852f07c2215c64f84a3182205c431d849309ba334a13dc117022a09ec5f986290a1d157e5fd8331214e00c429c82330eba155c1f6840517f1143617b84ba8a1700c47ee44bb89ea20e2198c41108463332189c03b172509ee279810f022e12645f9417189e618443098bf3209a143a0b7c5990b22307c13d8cd8826f0c3c8f340cb80ce03f404340818af6156c2b18561019602048538715026e1b5c5708bc502de143c1738c2c82df15ec2ad85630ac202048538715026e2b840b78bf1066230b20b7c71517e904de2b185610102429c06582d50ab62fec0b78bc521ce479c28c8c1105ea0ba45f881370a1d05be17282f10a1e2be45f8413797f60ccc167801d16b502062b085630af605c468d8081171a0c4c5a890a1215d02062b085630cc630440b88d1b0066032c575855f0a02142c27482e907da1ee43e187db0e7e1ca42878cdb17e604dc08b8491027e124c0c28080826f158c2b086631822032c174850f19b62fcc0b88d1b006614041f687b90fb6142c09b849302de15842b181711a36198c60880cb05f604dc2868aeb02d6)))) (q (q (q (ReplayFast.packedGroup 6 0x3cf46e584571e4144a637c84fa8acf11546e543c98ace178a0bec17d21a60f226f8c4471be1131605284c5033944860cb839099d327d465e89ec97df1bf46748beea23f09fc18e45718ae2093a867c6fd219e17c286cd0d92141447615e85d4a21b054c02945eb8dfa17ac27d50fb8dba1b5435b500f8a72017480750f78a9a30da60fc209183d43b687690d9a1b24242879d09f171d085610a83d6a1e32f742a2803f22b5435686a83709d6b150475a50df863a4356199831a9d6714f429b8eb2a19b14e429f85451f1543162b88250853b15c414e8250a17f184431d50af872e42ba85dca6b13ea0e5c52e4c778dfa31da807c031201e08ca80bc03d202d353601d8d4ca16314f474d4ecb80ba016c7654d0f8c8e15624d3c9a71a1d069610181a4a15f060c5cb50a9840e0d8c8504d0f934a343a853c18509ae06b2850c6ff07a1424637f85f0a0ff43342f7506d8dfa4352833c20f20cb1c04879410d83c607cc08649a7934a081c10089a6959b2b341cc83a514152b365668397143d3fee8c58ffb225104c62a781309f4f112c7994ba78df22e9a59ac6f9166a05c2314c62903b20dfa4e3c20d20c921664e38fa710b2116422a8f76a0cb02c427090de963f2c7c5c6505d80c2090a82dc151039d3ff63778ffca0b316cc8eb504d8c820c6a40ec39b073a285a39fc73f10392b5e37d8ad6953b03240638a9ca097010405f41c18276070281fc2f71cbd40b62cd85c29dcb38ac77282e51cf5266e10784fe931f1704298491d906e1a9242bc70110ad05fe36e891d0b7e05fc2e946398df2194431c4977931e25dc4cd836112e525de1ae835f12ed263e524898f06c625c2667c2bd199e0e3a815c017004a02fa810c3ff00e92fae0088bea834b060c0d24ad78dde2b5a337c0370cdd30a62718c28a02b0af40a24ff784d202a22d2c0a30b493fc633a865120cd3f8637d83cc9fbb284c563839f15ad3f4e78382df1d593e1e7458eed05ce3d9a7adc6dd0daa32627a2c56f0801250e2d989429d47035423b4ad58df21bec56a4ba98df62ea26f3c0d300e93606018900f0455355e1b08842934b083c1018209134916962d2826e8e5f1cbc2854d1b81a6059c03a4ac985c23ba250acad9142a0e7c56449419e3638ac1748ee4923b190483e489b91363f2452483631129226e48e894106c2226a688c39507420e8c5074d0f93be07f45094c7f8dba1b5435c41c1874231fc8b081c095cf1bd45734d0d8b461102407c623101d33ee04d809903f1337e008801301c12d7e5af87e899b30af48348ccf83d60d22666c6ef1963137c27d4c9f86c613845a04c9789ae06145594c87844e0d3263fc20107420f3263ec5210a4e178a637c35d14912a8655083ac98cb0d241a3816704a12e861b1919f0c662e82630c63302e1210e377884298b704cc0dd48438406210a3a4c1850e924622628c04902a9311e0c78c41857a0e3a61ec223044e0d1a421c3a709c618cc42184fa986f159c2c54c338062403c28542658bba099224ac4950abd2e960198ba497f30b041a446c18cf6062425f466f8a7e08ba335c66f0d8219aa42bc20f07422fe2421c8010ffe210441b86690d8a379a0d2c1a509f11f4e42187d310ad30c6104815d183d1d263a481bc985b01dc1f98428985345b48eb4b3d86c62cf260bc4df0412305a612cff10cd1308e37c84fe983f42ec27c4bfd82760d8437c8bfd23952eae102813b01620e9c5d54c1d83fa1bbc2718c17a2da1ab2608d09109f530361048205130d302637c8a8c834b40fc0d24ba580ba46c45d2807c95bf19cc56f4c07857a0c6a601c4e3074a2d02600c13309552ffe15e906897fb07644474bfb82ba18a2387c7230e1d2fe627090be8d871be43614bf58ca212d2361c2090d852fce37e84fe97e305740bc4bef8dfa13da5f6c6e90dce1b8c1a6838303f12fa6329835b0cd92f6e1f7864b0ab12f4e0188c08978b45ec0bc4bbf9fa637446e384491b912ee6351869f1e892ede349880a976b00c4285805d201d1ea63d4875481d31be40744bb1a3fa1d62074c20d09fe3f7c0744751874a21220e9c03b045d05fe36e86d50ea105ee0bf81d302f52eae271918b207e070227ec6f309f92ce659c8ea31d32111c757407380e609425d4c3cd163e19b25d3c633184a13fa5c9c63323492e46104865302ba1be427f88010e821e3c420862902f20ba433447218e4201f25c6c6ef0c6619a25bec65302ba40925bdc06700ca0d323b1c6f9041213fa120c76304811f2e3b487cb20252de6228846496eb00bc6ab4b3d840e2cf25afc7b507992d4609282ce968b04840aa4b41a13240843c94b3d8e0243c43c946398c7213fa59ccb391d2a11347484b398892114c7504b35a11a13fa2f5c803105617aa57cc78d15f12c5e2098142961308440e34b0382be448a57ec613022a0aea57dc11502812be641f86688d7b088c35e4aeb87b63602570c20920c92ade1738bb693af14ec5be472f8a7a1cba4a1c4d523511dde2e687769277080c8dc48ed8416443227ec39d09f902861e080a089d3080c2744253841a094a0f4c4d703d1232601b822e916b14dc85b48a1806a2e9a44fc3b92059215e06791389087062488e4839841644c2416c30d23d51fbe2eb8c2886db00fc1b647e3873e47123e1c20121f51efe1ed88568f6f086441647938e02) (ReplayFast.packedGroup 6 0x3f0212dc5371d69096622b8eaa847f00dc119872b016508f62a385c3045b147c28b858a8457148c28d858a835f14ac28e85c2823708948ad4119857e0d12005d151038d000e63c83bd0782000c60c920b04ea09cc6508cbf08a22d2a001cbaf05aa04645dd825504360ef41df800306ee30e49008097195a0fec01b83e1001633145b48b87022e08ac6428755160a1c2c03084111935002e08c800306ee30e404b8bbb006e0efc1de9201195a2ebc16a82550a86201c30887550eba1d6c3b0873d104a1e5c4508b8706063174005811b0cca32e4213840f160a326c2b2918c82372c9c1b2400b82322eec00183771872025c1df83bd240232b401b88070eba1cf44508b87175e0b541818c5d04aa1d6c41287550ed618442a183e107f6086c08d800b0ea608fc12f400b87820eec12c8a2a80072ebc08c8bbb077a0efc0018c392402025c656803700160c0c61782b7170e33143ae873d1141002e1df83bd000630e49008cad07c204645dd8097006e0fec5d782d504aa086c57783b118ba08ac3aa875d0eb61dac39687a704b6098414582890b2e002c11e832506461c5c08e810f05a6188c662822d035e077c40883c70d360eaa116c3ad01660ea434d820b2049002e1de83bf1499000e5d782d502322eec12a82b500163174190822d0a06000a005c2b5175e04645dd83c10776002c40f82b7006e00c45a5809d160a0a0407e8311197e0abc66285930bca461215bcbaf05aa04641158bba80172ebc16a811917761e0400585030a2208cc00282ba856b2ebc16a8119177609543aa8781056a0adc62e42b586423ffc00282b4856f1d5415b800b8f021dac5d782d502322a94130809d00160c4415c82ba856f1d543c08baf05aa095428885950b2e164c15b832907760ef452c8cbf15de0ec416c8a5f0c0a329a16cc6ff2295046e1cc83590c69046636b8c39102a2bbc12a83bd07620efc1dd897518ba0c8413e8b4b04fe09c416c8c79197e306456082d723e60f141e3828b05121dc43c282b5056e046c08c86190c2e40924bac6d7187220b45c3811512ea0b541878cc50c261b5c61c827f04e209f416c8cbf18322f8c5a54975905a2e1c36b8c39077a079c0f7827d05b231e40e38b4b05c206c44ff4815902a1b5c61c82d984e20b6463c46d7812e09fc65f86d718f120561de83c114511b5e1de83bf24022bb43c38cad198a275c5c344ad877a0efc18182ca8573184c662424387d6217a07fc207041625d2040c5630642161440a87610f02090c00482b880bf33e420a8cb701fe2f6421086d7007a1e84040853707b60fb43dc8b1d00be347c66d8b6519ca12b46248c27159634625b2c0ff17b2112c2248b650506346258ec415196e13cc27a8b1d011210fc672844b08922d945978d18963b105465b80ff17b2108436b803d18960f6c10d870b19fe018466940ff81fe32dc20a8cf881ff2e7464780ff09e613d48248cf919ca17fc2248d1881ff323c2f280ff163a15143d08081240e142a647cb9d09ea2ecc67c40ff8a8a00fc5ce8c8f0f42020411787570f8e160c2f28cf909ea03fc2414c8f884a33e25ced135196e2e742a184a31a3d2e765b29135196e323c2528b9c991f312c1898c8ea26b2d942258ce508ae312468c4d0b8a86457485f4c4b822e04546254cdb8c261844625cc4b19b6342a3d4c611092514262a891fe8a03013405f42418a12140c280824104bd142611787a90eaa14243b5825e907f14e4285913515351ea63d4822e8c5326f44fb813b148d0ace1aa82b30ca619d4314883f17191e3610981ca8c531e343cc8628a43b138c10190c2a4370d3c0fa4199842202ec0e641958332065290ac6a9224a3f82907c273186948262a785c2a40b1a142988435099d480e0cd868d071d07061ae81c0a3fb0d3c81b51c587ce153c8e24195832a00aa828c21120a147de1fe85dd08f547c634084d0a22f066c88b46858d0a1a2429851ed8a861a8417c90bea3cb035423d51d3854601ca8e3c59d0b3e13228e2c59f0a612cce13f828116652bae1fa870d15d508c617e823087eb13c427783f4a37709fc69651b989da13bc08b848ea3571c348d843f780ba0fda5b9c27d16e5061e3b5809504c2061c38551a98c360ae28c4c7cd0ebe142a8b3cbf322ce12d28c2c69f0a7616d2873d0e70a2a44027ffc3210456000c3aa85111ffd44562dc9114970b029c5c2461f9cc639442238e588c3b187c30e86ea829b051c0a680d6a197033c865517b874a429a4c7c5bb131d45d62e585f08e7f1cfc0a14bf582be2fd2869d0d3214145b637e91bca2cb0d8c80f51638a821fc43098cb2a2c315cc375515b84460a7a897d12f06991dfe27883b90b9e1dfc1494ff5a38e03b209ec03b04663fd409e43cb8b960f2a8aac5a70879450e2c38589207144f632486baa20b1c048a150978266425a02fc05f0f410f2e37f9105079537862a281171bc1321610c805b180b30141154ad18dfa3212562c39913d528465088ac5073e2b427eec9ed14e20e7c52c4a2187322882566cacd1fb92b6637e86f315b1275e01a89d6a24309a48904eb38a8a3aca858c5af21612b5e37c8ad6901f0c244074ad58dee2b52633c30718cd2fe632c8bf897f70d6c5fd4231806208c224ac685092915de34090f880e715dc039446189e211823c4c21f0f1144e6324831ca257)) (q (ReplayFast.packedGroup 6 0x175c379862d07ce0fa433384c91196009c47389a5213220043ff8809108220dc3da81a3118e25741d290c88347068c444886506c619a20d1c3a50ea243241b188a2804f22bc1f483e7099218b4258872b0de6068c1549071004e21dc46980c707722aca013c133004e00640b580bf1a611cae37988a31112224c274820303620aa4401913310dd199e379862d0ce21cac8c088cb198a199c4518889112613a410183a50362200c4738ac3055244c443746678c5a19c466288af074a239c48186f30c5a082427d87ff106e1a9440586670772234a405c65111dd199e10484fb100221043fe84eb1016199c2f382ab11f5219632888bc8e571b7433886f309d60f941f3818103da11f443284e31112231c45888bd117608241dc815f0ca21caa432c6710c5a331443288e721320e944008889118e22f4420836302e1219615482ab1206224443b88af11a608247fe8865073e237a432c86507b2058447d472b8b9e2d82258c3e307ce0fa466286710ce613244ae88bf114630742588f508baf203c31684df0bad1a5e0c7878c8baf321409986f3039e421c0558697114621bc339820d218613ec3ff8803106e2b0c35285b30bae22a43c688e710720a9444946978de6082427d88090f6a200c56187ff106e04cc0e780ab210e321434b878d0e56239c4ae88870ce620e435289190b660a944b646978de6082427d87ff106e32140c7869722b91cae3c6916511cd1a5e10483e307ce122c2ebc5b3031e32142eb895b12620aac8a545d783021bcc34b818f03da16cc39585d7126e25241cc8fd511ce486c67245d78bae0aac8a5892c901f2e0c0a8880f09be390a70dd213129d247648e87fe901f203c16a81cf07ce0fa426f8e611cae38f471282770c36417470d480f85aa203c26f8e3d87c6393c8788e129707129c5c14cc5a43a430c104888897071bcc1f283e707d2469c71e8e3b1706390472184e3198a22248c084c9041206040f686710dba11f445e84611175469e379862d07c60f9c8d388cb1c9e395c8d48889117e082433984fb0ffe20dc22486a4a3530f9c72b83e31c9e1bcc316820309f61ffc41b84490d4a19cc47951a78de60f9c1f49117230213240f086d1234e0e7c1cc8889118e22f4473815f0412194481b834f1849469e3798939112e22dc497865102be08241d28c2523fa239a8cbc25310f9464e30d905ca2bb1a9433a86731261252e1d983b912d224524a3c947194224524a4c94b0b6625228adc5cb0bd5452e1cc88e6865f4764197513585f243c2888c0b104a543362169008a19319cc37a86a8a0ff465c3f141f183e21baa82ec11f1fcf0ddc15d8fe70f8141660c7838a9fff0424838413d822e04f2556c2190a7e16448da82328fdb1fb45564795857a0d1c1a286db0f293fde8d587b89f8b0bcc8784fc18a8a08ba79fcf3f12b115962b2905c9f4f0edc1dc890c8fa7134c3e94f4587ca0f9c2408ea29e7f0f9c1f491f09d6b08340764c8f87ca0f9c6474e99818e3a5e106895fa32613ea465ccc512be232a6fec361120537e64ba88309a3f08348674d1982be254a408c8110ca221f2688c1e1206d33fe106906c99f3084c1eb4ceb88923e7a4b4c2a111cd257e4af896899cb258c4b68b3512a9257e26b895e99b70f9c1f48b9899a7172c8364cc5998a13742718958998b230c26a88be997f02c40df4cb982a212aa65bc2bd062d32b61cf91d6994f2b0c401916c969302c45a44ca18bc20f941f380df08f9326e0f581e30395175e1f283e70bae11f2647c5d708e932160c8918098f341a4341830b0d6d317606f8fc4989b118c7e1812b1fdd312e2d990ce987308247fe91af17f51fb61d287ec955b1fb46888aac985f3cfc75682eb1ecd309e61382f91061309e6138e1505c63822613c2e105f639e2611c2bd06e530660cb8ff697c7080c26b8c1097b30e648eb4bd588ae112c6754bc18b3616743754bbb82ba0d6c8d34baf980625e25cec361147d2e1e2a2921096cb29bc567ca6107322a42510c31106e528567a684551bad283650a8a21141a0e945674a21872e2882591c5171645051e0a3831a8873036421c4b4ba19a3acc74c85331d2d2cc65468361148d27664f1839d13b12cae3828b2a964f0c8c6fc40d181aa03442204b1d8c424712582c3771662098221cc4391fd9195e2eb8f44897b10ac32b911109660fcc25e847d0b8a202a577c4e1219d2b2e1068c228103184c16e8080958312048f24aa5978246c2504c271053d27fe22b89ff08b23bda4ffc41508b23c0a4bac2e705f20bf4710483190620b9417b8ef29063392416f8e28903b057490c8bfa902b07fc0589022900f0e5c87741bf83060e7c0df47eda3d2344440e8a088f2f1894169474b8a32170a189cfdb19a90756308811723f503c608b831305ee14145ea40eb81d607540784631876e05743a545b18c6216c4352479583d60e3a3b8c6f5030a13745cb472b89a610b430c46d78cb20d2c1a682c106e5186627d87ed0981185e204847c8b2f1a0c39845958de2416228ec05b0a6e09e2281c79510610fee83f909c85670e7415943c7832240cc14081cc878b17341d8c6fd189a45b2192c3251bf90eb618183728753047c8d44365a1923a7a192cf8108ae3ed2191cf7d08ae3eca16cc59f08850ae66e58fa71e410ade2a285391e4d0ad629e85370a82) (ReplayFast.packedGroup 6 0x3da20dec70f00fd030610390a0804f3fac54d4019920623dc00c80270a5a146c29483e30a460f9425d80c1037a06fc1158428837f082466d894f0ec6200c41584d312aa1be41f183e507ce06fc2d781d7128a120c216915b01c6360c7c88ba51ee5075e65091df122506fe269895507c60f9c42c80ab037e32847a29197122506fe1f183e7176621620dec42300ee006447b85290a46146c29684bb0412009c66d894f07ca0f9c3b18803158647044a28ea308ee434443e40c191ee00640138cdb129e0f9c0608fff0379030647b8019004e336c4a783e7018206f664791c1128903061f183e507ce11fc210894509a610b47c88f731b060a9c7d240199122009c00c8cdb11e5006647b8027003219240af83e307d2082406086150bae0d3c1b1821511cd05de85c912881830064060802704121be4324815f09de0f941f381bf02661d8c09b91cb10021ff40de834f06c61d043f287eb030a135c447896911ce05dc5fa870507ae07840f286b718f219c436e883d08fa075c64b846101ca21ea0ebc3b50772243a0dfc64907c60fa425541bd90021e3c3fe8873037a06fc38d80c9018e22ec65088b0837f06040c488b720d22ffc1588bfb116506f61d983b912d222c20bdc535173e205a00cc019124206f40df40c18032009c0bd88950182009c0bd8921037f057c1f183e90df2082459a91cb0c5a30020bdc3e307d2192465c40c1869e33e444d4029894e073a010c281039d0066448815f06c2194400c88e70df6081c010802922d5024e381913e80530d843a0884102f20bec3344021840e1bec1b083e307d20f345f087af026621040bd866880330b54013852d0052006410980930396326c0e7818f05a233e41e1896900420a048a04093804e006416a84a7012500860108cd4812714b401487050d6e1a0c16886db0d7633e41e18969050200841894019804e006409d88ae80330aa406082d5003200a40aa815f06c213bc1f183e902f21d0c422809302e205ee31684aa81270aa406088c3129622040498bc50302061479f40c183fa08144394027921612242488027115622940df8b8d108a201437788431112321445184d509ed009e0138489092214b428d864d07c60f941f489030dde18cc060820903ae321425581331c36484c26a84fb1f3a3e244008741108205ec33582a79fee1efa0ebc02907c600641f482a68183009c296851b0c9a00a41f1801907d20a9c244848706d2239c48186ef09220ee464284b10b9a0f640eb80c112b22b7c5c644b18556258a1ecc489120618cc3778027092214b428d864d07c60fa4255813301823464612436986d2009c24484910a5a146c32683a307b212c4463436987c614b428d80270c9a0fa400c802906d1124648183611121121e24484871f9225a444983611231121e244852d0a36009c3268491115624642438968896332144ae896709aa2d02248c4890a5a146c013864d0dde18cc24883a3096219448d28ba1108e1ed43c988a4896314b428d85290a4612ec1ecc3a30c661bbc1f183e917420f6410386c510ca485464284ab0266136470d44918c661bbc1f183e912d2224c48a8913041230049094489804e2362243d19f0f6620141ec88c7190a259c8bb895c87b300a41f1801907d20da60cf82a782aa12aa0dfc52d0a3614a42918651097506f66fe88d883470824666416d857a0c52013c02711ed03a638381f4818319444a940938192031c4a34027837e242c25880270126030447380e911e504e61cf909481d3138c379820309f61ffc81e83e307ce0fa488b84ab23021324099818103c21b440de839f125e40dc1a78d088183138c379820309f61ffc81e83e307ce0fa4601836312ba445c49c90970955024e27186f3040613ec40487b501261f0c4734093878625a41538133027204d427186730de6080c27d87fd0fd6061425f900910021f9427583d9090e12240b68fa701d203040ee8093018e03240628867121a24440078c39097a1f841b4416d89c61bcc10184fb0ffa1e641b3831905620af43f188de81d3080c27186f309f620242758631027204d4400884107b23e9c4348ab302be056c0b6816b034612443f080e9011e003a244c2a910ed121e1e1896912320ee424380c70552221a243cab302be255a153c4e30de6080c27d87ff207a0f648bd90a712d2239c1cf82a710da246449c82a9110e0584155896c854f1bcc2718185040613ec3ff903d22f625a4853867311ce0a9c0dd80af0ffa1fac804808f073e12fc41b88010fca1d041ec82ab0cce057c5fa8487091205dc03c80e515660ee43668867122e31a486787170b6215842c8874e8ccf0f64435892f12aa058448942a7854e0aa41558884854f1bcc27d880509d60aa443c83b90b9a20420dfc90b0962009c27186f3040613ec3ff903d07c60f9c1f481bf10de32fc0588897222e228c0c28c5b095506fe0df8f45113906fe27186f3040613ec3ff8837207a1ff43f587d107ce0fa486688a3222e225c1cf81bf195a165422888a9226e0a9c44946158e8220043b145d7980205e2258c027115e0f8c1f48cb8834718543178668804f242c31686f30bae009c4b481a30962222443283630cd22114402899a89630f9c1f483a51806138c66283630ce219cc26488a283470f9c1f488c7074a138c66286710ce613244ae4027901e))) (q (q (ReplayFast.packedGroup 6 0x454309878882fb081c0be41f183de07c21bec20306f914a637891588a1b082c1e8450789b24332280c3c30fd913a634086b2897700fc7e044af8e02266a256c5730801096e2a2825a81ff083c07f4461813e140208cc165023110e63808ad887c7176421c411b824a12b206bc019050e046c06b4393876e2df21bfc20318210df63798c2886f31bcc60b432b84122ff20e0c20703810c9e06e902085270d845c841ad93fe36f20c4c1cf039a3f5c8b48858804b03547f64017802e009405d8221044a0a142d782ad0552046c47c88e30b9a062486c82071119062600b822704460d3c4258fdb068900960d6811b0772088411280250a5221d4063829304160c9c27681890b7e0a14055874d111a057c4754327835a0094381913b11e10a4e47182ab004b14a447c8875002e06b401282130e0a0f1c47f86f70236031c2e683b90726223410288f111d6062433d83e284031d8c1ad84611001009608d8287055d005e47a80250c9a13ac30a82a90b0a080400b84e9044e08940d685d502360ee449a888306f20ddc063896b103a229a100c1ad0bae080414982ab0b7e1aac49242018bae005c1138225035a175449988c1124e24f41cd8201123d0a4e2eb8017044e08940d685d5115a009449a8929127e0e6c491820186ce1432012c5d711c6005c2748227044a06b42ea82a910ea1bf408d83b9018e2374475888d06f22b8200bc20111b6089c11281ad0baa23740d6811b0442089400b85cd0b0223e200bc22704460c9c75d84e906fa0dec08d88f50c9a13ac1dc837f002e0a4c3be802503be12bc0ae82ab113100963be877b03be0cac367401791ea19340d6811b018e005c2d785bf004a21c45778882804b0aa429640178442089414280250446005c25d437f84460c9c47a8221004a089400b837f0d9912ee2838ec286ff06b42d785bf097619aa193c4e9023623d4326828b05120c9c2c8811b0c9a06b41dc8705055622b447c818306fe0574446432782360a2414584eb07720dec1938701095e0aac471464d841e083410188b9055221c2257c6f90dfa25aa100c4e9044e08940d685d50236088432686ad127a24cc46084af10fe0ab44b085cd0dfe201c3d987b5040202ac14285af220d0806113822312a213bc1008225035a1754499818302360ee44b2865110460df475d8dbb05120a0433344af8d5a193449e88c1044e08940d685d5126613a408d82210446038c058902b1b5a0a1414585bf12c212bc4034667835a046c1dc82270446199a366cec30a0e0a12335c20f0cd6046a356c64d0b211aae0d6811b050e089c29291410d763194338c64906e519ae46285cd21d914b608d88b9127e080c29645918b22238a333c1df02ae45041a6464d844e08940d685d502360ee415482ab11ba22b447a88f911d6223443a81830dfa031c570450d835a089c110850c86ff1bf4275871b03be209c3cf85f106fe16bc33886b889d318541558615035a046c45688f511f20aa42e686fd10ea0a443be9045100a209c27485f111e216bc34087308c2b238c2ebc5290bae0e5c45645d791ea164625d88ac8b0b089411081ad0b030ab42df902b050914b62e68aee8a53089c11281ad0baa2372286c649062d12be3d8882b0f661ccc08d8221044a4244257883887c719440af9024872713bc276894c835b0e4c0d683e3120e0e6446e44b1832206620d6c1ad07c7143447141ad920e0f8c3d68837035a137c47a43e3a1d223d20d6c6f5035a0e4c08d8221044a0f8c35585af050a02ac8478933118202ec29643e38cea423c49941ad872614340cf8715120e06b40c1892b20f624ca0d6c50d0726067c38a8907035a1ecc42987c3127a0f8c379820309c643721f1c221044a24ac49e86750de624ec25783e2835b20142868393033e1c5448381ad231624f20d6c747044e088411287c30f5a20dc294893309c624ec0d680ab02660a142d786ad0c5a0c6c48d8975096239ca294c52909c623d2296c58110fd14a63e187ad106e1bd40c18221044a2f642578b9689bb1ecc3eb91368727241c11382250716063c286839311c60e9445643938a1a089c112838b031e0e3433883930442238c47888ad040213743b884af224d1436154850c8a37084c8a7450d855623d408d8221044a21d447c8907041a173426f8253219e12be2d784ae8237233c08d82a310e9046e08d88cf0542238a194c763100221040b8815f05d2473208dc8f5041a419446783290192046c46788f50a360e5c1cc85cb120e22b429484650fb21f4439a87fd104e46fc84e84590a1914a62158577085a23c228dc2a511f1046e08d88ce8653146c474411b82362372193c37d064e0ca481245238416428208dc227044a0e2c1c681ed0dba046a28dc0df0bc2046a286c5cb212113de381913a897f1ecc40291bc897b3dac74682e71ddd12c609982e9096112ee270908e8963089c11088311d1d0e4e0cd83928923089c11285d48917176c14f448986ce07d2243c6db0da634441c744618ca605743a0878f108205e45fd8669026646ca1f4c09f22150f9e2b185390b090f966eb8f61036638fa1c9c227044a1a341c943e389c61aaa078c1b101e10f6610390d30a190ece2a083ec86d31bf48e6431383c640da153c3a5211d08ae7ec8dce842b1b6c35b41d79f0a37a42278f74837f122c7ae8f53088e) (ReplayFast.packedGroup 6 0x13844f9494d97ea299a499c4df1265252e1c8819311220e324a4c4a70139251e1df8581005607e4095834c928b37546ef8dd91022367a49fc5790db6326249ec195110d1dfe1b882d30629033e067877e9277304c5844357937629ac1ab8a52927329ac5448a5d13ea24de37d90ae926b29fc26d89f4926713944fa47d3947a29045228a250fa6290a1b2c3651b49159e2b38f3892630ef40fc492f8db21ba4306492d8da62f3a495c34b069a0c041b949298696308c1a6492786720dc2492c4a30851248e2c0837083ab00bc0ea4921877e14c446d862518c9247e545906714e1246e4d689b306be26fa48cca4b13820d84548491780ea1ab248ac61d0c4a0c6a45bc627062d226645b889905e6397a489c36d1a1511b600e846d01c1244646d834c8b5b16b4298490f94ba19d4545466d8dee19b2486c6f90dde2b92485c5410a8a42c475b4907938a44dc4f2490382e6378247fc3bd0dd6238e43488e291f71b6c47d41298252126247dc5ad11b523e690084aa91ef21c434748f38af214c20b4c01b02d10676035824c81ef03dc437819c81ef040c07b81f891e3236c37548ef9b4a43c46f148eb93f629c44e08a91193e2a2a474c20303fe261a473c59d11c71a1c29848df841225ca013c665004d23767da86651f65236e32d86590a6123662d386ea82d3008c0b448d392e226448e78992919f18944ea48cb9966050a040c6650a6a0202463c5790b09231638c8dfa918702945c748c18cba21c245fc2ef149122f611d82550c4a0d044388530915f22bc7a648bb83da22e60f281ca916f226470848b3a1aa0dca458cf1b05fa38aa164c2c90a61224e4498f66915f3d842238f5891571ac430e48a988fa120a0b1c02f02c5229e17a8e8e914b22946d585331b51229629c853f1c09228e2e79186913b02940fc489b84d616b244cc2f105ea3ab244bd1c92415225635081b713f5224e17e8e3e91231894167421b8432086c10e8e6b04e23ae2222c4c70b4e1112447c685099d0e261c4826e911b1a040ce45f59f8617d46314197832e22260c9802a910f029422147439bf21d0c7064313857a0c4a037c0d7053d01ae037806b03f122160f690471fae176423d48838a6a3f8a440c541216d1fc61748afa8edf1fc43b783b290ff1a0c35b47ef81be1fba43ec675073e487243dc213215921e617e90f090ef110421f85a7099901b60fc86ad10e5017e02f806c90eb017c8b7482380be208a2b7c05f0add21ce02f8b4490e3017c5e0479780be1e5a287c05f0a1d21be02f8cfa8c3b017c30e452f80be14ba34ac05f0d291dce02f87728c4b017c312412980be04a22ebc05f0bad21b602f917090a3017c428486b80be41aa2c8c05f0b2121a602f901a8243017c09046eb80be1baa0fcc05f03f1219e01b80351c15068608981a1028521961b18c6c90a7019c87f4845836208fa408c6111021210e3ab87c715e920f60c28be290630a5414247e18a32162a3d0c5410f411ea687f82a5211108c6008917c80bf08c402f47a185d2428a3c6c04302a91b7e26a89f28a570a7c15744f585d2458a02cc059037913ce0a8878c8973057c8e6432d84120d8459a4231865a1b7c27a841b04610cb6223844d089e0cb46618cab165e2d3a196c44f04621b7c20b8853108508c636f852b089e111c279823119562cbc5ca423189e61b7c295844f04620cb420c8b2f15e50cb620e8b128463128c19687a109e61b7c295844f093610545ac8d0719ea12e408b87a90fc21d7c1188283179913ce27986df989220c2295c52b09eb21146528cef08aa33845978b5489e713cc27a883d1766210a295c7a109e613d4670848308061064664852b020a20f2295cb0d01c62ed45e444f389e613d4295843d0dbe21944218cef082a2112432c6df09ea13cc295843d0c0a338236fc44f0dbe1814429c28116b11b7e22684f509e614ac21e8843088e1054661452b8dbe147c293852b0ccd1b9e545863315111b7e37386df106216b4139883c908b114c2268ca49087340c2268ce0907b20f45b7844f19dd20f622c844d16a920c627984f5209220c441e8459082a2d6241ec831082a340a418c831198611645a7483188a611545b7448789be32f2189c367090e333c1a486d10625208e020916e902f184c29d869f0b2618ec419876b0f022c12013c0272361075617a817303a920462a29054901f30d4169480b89be136455c47ed8b9a1c1a3ecc4df211d1f2e37885b323bd1c5606387148f63138488846e582ba057c372406d80e201b23c9c6f10c660d7c353912518151e260cd868d18811dee3828c988ee32cdc22185a70d711d461688fca8e873a3c1748e72878f084c38283c68e6b0374015472b803209ac4fe85308c33061410186188e2b0834860456b854a482a1fccc7307f1124e08b84928a4b14942b6856b00ea00aa387c21918091c1e26f8c4a8dcb1f2c2b246cf8b5214c22b7c56f22c11b361af8b1f23b9006600c898e8d7b0064902468580321a120cac0190329002e00c800a8d5b00648a8414d80320532355c019223119ae00c91428ccf006488a417f803205fa132c01904c9193600c86e48c2b00648d645df8032177a2ebc01920ad02e600c80b88ba700642e9459180321af22c2c0192071160600c89e0805700640154531803214c22b9d10f231505f60af817c8a5b)) (q (ReplayFast.packedGroup 6 0x255c579816f20fa0eb402080cb0b0224a436b841d0592010405f80870e8a09cc06580ab12ae24b400b80770ab2174c5d8860d0af2208c37685ad03f610ac0be8a6b09fe200c56180eb132e2c0c4b9417d87a231b43d987330fae03ac483866702fa2672333c99f073226521d6c41d06e224b45798dfb050a0c6c15e856a82df0a9402140f38086047c20886030bf20dc400b85b90b7a236c57980d78cce0c6a033c93917922e52021c427023e0abc1b88afb0592005c2088043008e021c2c080d700ce1b5c1f788f28087300c08f855900861aec0794043855e0dc400b9085075a010c13388da81e71c2460185590822047c157919b050e0dc416a82c9002e437c18d83370582177c2bc86eb0a621fec2d480f302dd23ce2ef829f04ce236c47940f3891607940794c038822047c157919b050e0dc416a82c9002e0a0413a8b8f00860c6c86f83370582300c38488710b8615440b74c038b822fbe00c85df0af1010e57d82c9002e010c84283030b02283606b912e82ff16fc0bf860c927b3dc42268f7e8bb33064015411f86e6041c07c85d9010a020c00b8c030056104408f80fd014e03e423b885b883a23122ecc11f01fa0a1208fc0850106005c08380fd023e1ab40e6411f84ea0214041801701f2041c1b98c0300560b541b8831f0b5e03f41568411083a216c23b91e50bb210dc49e85c516b23d6c0fc90150a320cd424c811f1d1628345668a1d17dd216e20e80850106005c07c810706e6300c01582d506e23044348885b093e302c7b38f4d1d1620447af485b86360cd442d8c8a98170dcc04482d501fa038c181849f213e311460590f112d9304620e80850106005c07c810706e6300c01583710b5e03f4156834f202a284416a8be11e9928465068acd123a2fbc65e8a1098173e047bd8e931bc6150c602c1b7047d300e090812706352ade17c82df1df51d0e6138742823f43c448a8f4f1dd63d546ea811f006e2ada600c54310892ffe0db81b11c9d0d9649c836521e22e525fec2c120992f8e5ed853097c343c46d284551d4d2f6635886af11e105be0b78364979f088c86f8bcd209a00625e6d2090e1221c20b7d0f11f023dc476c816f1c992f2622a8df081e707b40798822978b1b8c47d4a3b949228ec1ad89ac97830b4463e850e976700f485a49918056049e093899097632bec5d84b7d96fa26ea5d8c19123052e5e51e8b9714892df65d889a084573f641158b7d088e37225d8c9ad136213f44e0443d8b4610f25d2c39514b92e8651f8c6d148924c6095812712620b3252bc5a308850d4e1a98a5692c73a4c12c8da491b31c144b145a38b4623625cfc59f2412153c382863f0d5e099447847fb9a1a1fea5cecb2324112e5e525837d13d12e566f1844f1ee12e4617182f91ce9246e48d8b8d971a0d8c6374b8d973a29ba4e8c51513a12e0e5a1845718e92df67ec8dc696ef3b14763844f1b5d2dbe363912691e30efc4784b619ec237dc0d88e5a8ff71fec3754b599eb640b25aac6f710292c364de8b0d14d92d3e23d86e30dba18ac13247e18a421f825a2c39914b92d064d8839913812cde8368b1e84d3005c8e28c5d09050896112812f240209a40154b2f83ce071a58fc9f7151e2a1c1be8a5e9627099423d4a118b962842586c36315192c2646d86aa8e97149c3a54afb802a41ba579d0850759199e19986250ccd2bbe3ed8b7688972bbc2258e95089e3682225c4470896369a577cda31d221154750490d857a0e321d6c2c90086021c35583ad16f5211617b88448c33135c30c481785c6205a194c6f90651002e00b800a8edf00f43b741a1806a0682407c623101d1a1e0278d2e858b1a1c162487f8dee2432256c70510fd01c603884ac90d708ec4354ae58aea1baa194c361065120761db881c830f08740c345b18dee16c2078c03b01e1193600b864c8c2b30f430a4adf88f201ca333c5bd002e199c2e9857892570dc41648017008a41d4491892a95b3138426f89fa958f0bdc17c8e368593004c80c419383260b22562cc3518c516b600b85ac913322648ea4ab385f20b8c73b4aad94d629141ae89ba95570d2461e8580834b069447549399f3e37dc2258f7a834b24cc49c8b4114b206944f64939926624e2520c36313d9285e21e843f0a3e006c1284a1394d62a241b189ba94171be456d46cf8d9e1baa4f2c3450696089c46d46ab987a1aaa3dec7bd0b69278679e8f2108a63ce24e2ce8121e23c924cdc4491e690b2600b82c90721264e49e81f8932304ac0fc42c5858a0e324c7ca1d126925d62538316922b25d448a435994b229341ac8a6084f7263c13d8aaf07362b1a13dc27b07422aaa4c7ca1304f6282a4bacfdd074a0e5c531491593f62b144f642b394a62a2c5228a8905662972424c6f519ce21221c7c09d12290b2613582c9071d23e647c831a8b5b174c2d645018a023f7248ecc6d09be138450b44fb8de6247427d49719b0a05cc72d437d873e0df24b6ce751d4a3a7c73791931d1525ae38186b892d3029421f49678b1214c247bc19111ed2596039842892c71a0437548f783de07c40c788f692c3004c16c495d9eca375c22b8f4c875335ec1d48d5e92b72ec4119486b84aa21aa434c51f0a4e1974434495987be2ab24abc6d10dba18324aac017039a073c02186ac92a70654265495183d602a42c0494f89a6) (ReplayFast.packedGroup 6 0x15be034806305420f54486827504fe0a044a88ac515f615ba562c67d0d6d2546034806305422bec486827504fe0a043a5856f839e12ac24c8c351f861d0c4a843118c7e1abc2b7801880d309fc03480438552010a034c42300d105ee76c8ef5159e3dc2034c36f158a0c44181908300d201540a882c905aa09fc140842700ce2e3c5f08ef51efa117c7c08f6d1ef6184c499817a959f464c7bc4ac580c60f541dd827f06de09d44c98ab38c920d924c9c31b09562b1447c4951948e29144be8a250f6227a249fcb911fa5221e5598eb105be3c322cfc59f110d24c649882ce921b0d9c031411f8b3e11ac4c940f381e6047c75682fb1c2123ee345890c8b4f169c817488d84760954127824d033a21ac00d801d111922de51e89e9072e28fa268c68509a1228e4f680b1130521f623f900c85eb129c35d42dd90fa0bd416e8e2090fb392416d8ef290d3444c5334839824a143a0eac6650a6a075231ec2c10c791dfe7ed81cd1fa2245a070c01d01c2049a32bca6b07462a2a2fecbb91e921a847a145cf83e6254411a910c8b0722dc506429392fe26344c5896f130e1bbc104829286fb261c4bc898d06fa2602149c201052514364c18987175e2632149c29312f9125e26f84fa83472b8c15582a5092e09fc13e850d1236284c56f823709d6217c23f85fd0812160c32b8a6f136629c45158a6514b2299c56b81a30772173c7f84657a0ce2d041b18ace8b07192483e8c171441143624b827f04fa2b3226ecab50b06261c5448a3314e629ac56b84dd0a19160e24386f3130628ac4518a64892f0aac57184971236195c30282810b05195e155849712361dfc15282ab055a02ac4f0847f0cae261c5448a3314d61bec28690eb1071195e6368a6f13062bcc565449795c60aac00b84970c0a0a042dc85bd0b7e160c4258a1315be236c56d887d122a2b6461345838bca3cec73f85390b060db4117449795c60aac32b85fd092e212c5098adf17b644f447d887d122a2b647b58e8d1f8a3d4224bc4970eff2efc14244978cae10242fe860b15c6005c24b8d0f127e161464c44978cae17f4305847f05aa2b8c1558ab5092e2f6c4e288fb1265125e55a82d51336271481790491266149c3448869092e05443bf465785562b8c496842902fe27844258a130696059c5ed865711f6300a0bfc0170e0605fa613ce8b1ea23f147b54c2583e625422c1c7570f8e160c2b18ec098470df451c4ab5951631b453849e393c62ad2566cacd183b307422a84571e8530766e884531b9d2efe8958bbf183311fc38c49699bea30d44b44bcf9bb637547a984591ea12b7e425879512352b6e1a581eb0696078c0e642e385c60bec70f49e393c60d8456d499b979e2b7c229899a982f1b6c2bc4c0b8292070c02f802a979f3ca47a184471e6d125e24b855e83a3127c24e831d03a12b8e15586010b1217ec3048c0b179e246c42588fb04fa217a47dc11902a2005c18e81cf093a09cc05b80bd15c600ac36d88fb0e8a157c8244c11947e29641ce8a709817181c1558bcf142618043048bb118072b64425891b0f2a24547b04bcf8c0218244f04bc9a03a27aa36fc4e30dbd2ec600b866b0d710b0e890838d05860e4401581eb03da01d25cfc2a500e52e565c08c5096f718fc322853096b313e4579cfdf1d6a46fc0638a2c95c702f405b86aa90fb246c509862d0c92245456c908f11d627b443e8a5895bf3c942268f1e95ab21bc05f4acd9e523c9422c8dc69443005c2c2907c942309ac2984a0d862e487c18e435386a628ea4f7c04b20e51ef629e87bd07d926be13e831c933f3cf479c84591b9511462288f32932f192448d4995970e3c4a4b9c6950a6124e646d834a9257334c4f7429f8bc2037c14f492992de262c1b18982923b160403a490787ae07846fa48b18dd615bc32e463d91b60d1a31bc63d0a0a18da457cadf20ed0d5617c8f1486a70d4c4df8355135d0d4e1b083529127099424080248ff717348364797916239ea333c12705a1159e2b38f208b5b217c0338b9f171d0eb6132847486cb48244e8864311810a5e3cb82d30a3240b2094c129095509a685083d115aa2b8a031c41d00c5019680a88890715018e021806304fa09fc084885e80c7010c138804504fe41d4043806500c60dc41b9892b060244bc1578427084624b2021c043077e0dc20b7c60513a209a415740438846010a023ccbd147d010e021841d04ea09cc42f4043808605bc1b9830514420dc4156834f008e0a14020808716f6109c496404785aa0ab416480170a9e0a042df85b911b62dec0438047039e019c2218789052e0b9674590f11e990a5e5668be1123a3dea0b7c16f052e09d407e841d10bd0a5e0b780fd050a10440b783730086153c14b8b5923c90a5e20e80430a9e05bc07e80830c9a0dcc1828371010a0d3c14b859f0c92170a14bc2a30b5e005c07c80fd12a20a5c1a691c30dae1b6c00c838d142222ba14bc54f053a440428f8bd90b8505f677682e51c7d05be021801705922bec1578373060a05bc1b88041019609cc4918a0c82df1074213804308220abc00b837306e205bc14b82950c86192c479416f86e60c1416a8a2106e20a142a786430bbe05bc14f81f3238647141b2416f8676091c5e7411f85f240fa079c8931d15010e1b9842700860dc408f82c9002e10441a780f3125a))))) (q (q (q (ReplayFast.packedGroup 6 0xa8426245cf87fa10a22e2ca911512138c4fc456f9452175461189e6899f02c44f344c39afa43c46ad406b93ea01ac4f88d0913410806100898a89331bdc2f842018df225bc100897e88ef1be43344475930a261c4c58979130219ec37c8618806700cc01e8d46888b1fec55843a9951629c45488865138103764e8848304660374128436d816e02f4015436994e2475c52c42e7872a27aa172c47708ea0374862425b98da27b2119c617090507de0f681e5038d075e61a8145088505ee445918e82df0cd419b838703e207e2097c2a1147d047e4ec83950746276a07dc2e11c21019648a8ace808705ec4e8874b00ca010c00b827f050203ec8e2806681f70b54172905b099e23bc5f088951f010196021817b04fe0a0462a837305420192035c11f135101962d7874b231e131435b8af2808705ec035874b055209d413f82810086463c904830520b6048c0b7404380d605ec1518481055203ec0858043002e09d413f828108120dcc1b8905b025e346c0b78c07057a054c032416f922a2b3c499891e825f0efc18f82d5047a274438480e3124e0cec19990df04a207e4438812f093e015400d8445089608cc878875503ae1e0461983a880d7108403541558b9e0d32035c17b00d6153c2048483205a47fc0aa81f708f90556204874b02de463c1ea8367156504be55286ea823f288c50d91cf143d01ae204817b002e09d413f82810b5e0d3c4e8874b0906047c1dd83d307aa0a84035836720b619744c9887102660c0c0a5815305261754106812f0dba036423e8155186a131c58f81f90dfa055c2b791cd23450556347814505b1036606c8734825f1bac1c685c5166d01ae140827f04ea102408f82a107aa0f4c0bd874b008616bc1b784c505ce01ac2558743025e17d4261849880d7005c2048281008609fc13a811f07a605ec4e8874b07760f54150836f0b5e131417386db0dba01ac4ee831f0906117c1a781330baa096c235887300260b6461a8b7d12ca2c7c0ab836880d709441998011003a01ac3a188f702a90b9e1dd84830812005c17389dd063e117c2ea825b08d21bac19b8ad90979096e225836d04b50b9e1dd833b06661bac1738469089527763bf814f039d047e2418017055e0dcc1b88b910782317482d90df02a60ce41228217023d11b600b8199029e1ab20bdc17b0d621abc324846d0086005c1b783bf168a0c44214496586de0d347e1883909551ade26786b71d2611546d246b7970e0be47c0462b942a2b3a267cf7b170e3a9a0bdc4cf0d6e0d9c16a83d50502010c2368b8f04ea09fc10a90fb13261dec31588d9093e0c0c8aa817a90db03cc26246b7899e0f54140804308da2e3c2dd85c1002e0dbc46d886d21f61adc46c915500cd25860798d15127d21b600b85c10b76236c315d0fb168223641fe847508f6036416c44cf86e20a0423680430c56304c13f85c10b760dcc08682a301c621b400b88db05aa25141a68303158a1a04267844101120b945f08e931f02378c6008e4c928b42244b2462b86e20a0413f82750b7611b41b9911d055e005c31590fb0032091c050806690db0dcc236801704ea09fc1b8911d10da0abc7ad862b23ca0ff400c486d802e09d488e827f053e091c315801888db11b431f86490b76170400b86710552120c1328bd906dd0b9e5c3894505cd177600b81cf1fb63f440a791c3049601b22eacadb13e911b600b85c10b76175443682a906de236c204848305420f541e983bb084209fc14085af16821adc23688c70bba1a04125833912c211f47e884c5097a24d64a7893492c3258408f4945970e2ada436c5d506e51fce2698ad30972277233ecc6d157a21b454a425b8896096c5c3822f16ee075c3aa85630e1a1d843f9918d1aed175621082810baa19f41e983d505420d9c4a24adb930e2a1c5198b551511251682d8215111a102446345d584ea09fc61a85d511f30c0c562467d84fe2514315c67d042a18ac5fe88f88c57127c181862a958b322c18d4945802e006416a85bb0b8209fc5df84ab02a6052c18182150842010c13a827f050210244a288c713931b542bc42158da608524a2c4210d22005c1b8824b048e00ac157808901c612045dc8ac5128a27245674ac58466112c3ad825b21e220945628c0515b52efe2108017093e23e486f88db1eb610242bc4b8f87822e3a5dcd0f3188928b62e685cb14592ebe4358018971f0eec5c7493f927e3e1a552c86b0bc525b63088aa482f70b944b68b8702f52e46157829f09052e3e82182ae97170f6c1f08f78968b1a548184b41802e17042c286b685cf3a2477582e71ea92bee313919c918f005c2e088c695e73d345c38e8a870f07e41c3866695bf16041a648c78d6e1b744634adb9baa37b48f68de484b7096c2a185391f1908ce225836d17ba08cc29c81d688db0eec00b85c1095a1adc36d86dd0cfa16142878b8b0cce15e4011846c959f3a345c38f50958b3bdc76d8f8323263dca4e4c44f08aa3d2a4a8c9c913a60e644e5488795162d14535486d8b9a43623c6c80b157d16b60c884ca8adf055c0f58fdb183e0e2c58f89c1135646544d044bd910e12f2262ca47148a25f4512812d8b9a33fa034c12d0989010e034827f008501a62b7806900c60b2400b8281084616b22b7c42300d2018c1e98afb121a0efc14084110ade1e34436888500cd) (q (ReplayFast.packedGroup 6 0x80416684a704fe0a0413a891b014216fc098817b039e140477242cd840216bc25382cd0be2080425382cd0143246c05042cd850209d42d785bf02f6073c5cb40a18402153c1408275002e2e7415785bb0d5e1ac416680190bbe21ac25180a104550b3615783c10d62188430e85e1177208ac20a82cc85e7250417982ef05d63ac23b8c3fd162508061008605055609fc140891b0ee211d45d04771894a159a395c42900e6068a394ca3d14960e6451f4365847609545e6834106c91b7e31f86af0d622eba36ed19908e9053600b814c8dab1c644b441038776236207bc10301ed0fe61ee83f88d6f089c45e467d813e1dc22fac3a30f251246248872a8a5b0ba429645d58b8e17243a9459f9506135c544459188ea400c7e543ff87fe03622c1c9f5125627da2b7c47d036e06d46ca44f9802642aa0c6c18d039913160a78149005512b62fa8b6088fb38ac78b81b31b890da60928b5115f60b2a166cdcb1e66113c79c412b859e0b340958df480d70a041b488f7039e01aa205c66511050df6290865918c90da61b4820102a201aa1b4d11f040301ac1be827f04010d5611d82550b21080610085af0be209ec100c06b04021d2c1aa8fcb1a2a102c4e8801704ea467461a86d111ce07d42a88133128211f443f83690cae252a23eca9109be2a22205c355040201ac23e840b0542246a205c2750e9627442d7840b03ea1b4c3688a3b118e3192205ca4908162ab426f89e310ca274a23ec06b04021d2c1aa8fcb1a2a09d48ce86d103ea246a179ce8d05e63daa222c67d15261114557447588ea243423e88a71c1911f617782ed1c2911d63cb8ac71d0e0bec705440b94922ab44bb886d041a0fec68f86650d8e173424b8a96840301ac100837d91ee0082100c27f00d6080467c827a8403080413a835500d633e448d91530b823f2c7e187291f9634542909199026612947e580170526120c5c885e1117a1bb44a0894b06d22e94535436998da1fca1aac02100d50a4e1aa8c2f05de0bcc745420180d633e4157406b840209fc13a806b052615441be874b0b8640b41b488f707aa249c4b287430b5e17c21b4c293040209fc03582a10b5e0da21bec293040209fc03582a10b5e12b41b4c4a5082a226426242938b5e01ac15085d50526010c100827f04ea04b42f88c35143a250436f865512320d845d589f88527010c100827f04ea01ac15083d703c237d41b485af098a0a4c7e5436984ea01ac02183d703c237d4382820104fe0a841dd85af21f620e47e584c484030804256874b00d60d9c4e883d50776010c2a888c10b8508061b4827f062e0c74140806b054216bc25284750da240dc0fd81e50dba175409682bd0d1a080450e840b08560df223ac369050209d403582a10b5e04b41c88c3503c207b42cf90370daa0df61198066825b17541be8b1f025a15ba1b4c27f063a129403583d703ca078c0fd8275120e170413f831d054216bc1b486db0dba1a042c1834b210a251421cc233085611d449a840b8baa13e43ff87cf0ff611721b4c77b00d50b66205847c80d709fc03542979bea0b4a037c9ab146e0d8c515406b87ca01ac18e82970e9601bc7e5891304ea0abc1e080df12f2154410b8667186a04a2037c3e500d60c74140891b00dd0a5e03582af04ea0f9418e891b050201bc4898fcb01be178444c841504660a4c61a859f1be90a4e7e184aa80df25f403780b11b2a374c6ce8dcb10f210546e3427b92362e8212dc4e1169101ae1f2806b04b6246c5d08ab51266250212dc2af07ca01ac48d8133094a1a445ca849f052625047e59003002608ac16c859904b609ec4a5425b89c2096a149c6b7102202c4037c25b140901ae15783e5062e16bc03582bd12fe01bc48a88eb12663c5a037ca13161a24a421c8ad922da1ffc48a908f106e0da2035c3c107ca0c5c0928133109601bc38482970b320a044c7806b052602c46e7406f87ca0c5c4258125094a1a4484d8275050243ec037859922420b64115406f862e049416a92011022054c0379085111a11544e24355985e0d5473f498184c634524bfc3170582049400b81530b8200642ef824704ea01ba4bcd02d23fe08cc7f6494b932a39ea4a0cfcf1e2d244e2418898921b0bc417582f31c91223673e8f2312263caa408cd9d1ba6371c4088dcc91173c945c38e8085bb0b744a0486d95620d8c4e744ad84fe12b41f288f7008616bc150841510d912b61f28705095a0d9c02184050836222c1e982a111191fee05884cf0ff627da25ac90d06e10f9625a870904ea09fc14080430aa240b42e1874b11ee073c4a589270a0225943a1841507ca3d8450284df140d259648f82cc929712d438480430aa2170c47b827f0636247c1b849278b3a0ef4091894b123f0efc19b8870896b0abc1b9801711ee09fc02185510836101425a837091ef129402148ef89a6138450148d3917602fa172c47900e60b9225ac5bb11b6437c5fe8bee866319440af8331096917d62fa83e481e33d847d48e5b1bee03c475348a9880622a2463d19d1a2922e6500852116b5036606c847a912b0ef4165488b8e0a085446343118d620c423a4c38510711cd60e28c0a8dbf25bc4c6898712fa25e44c28c0d02761b7c37983a70e911ade4698a488beb06d40db8d9883ef11ec44288b8829b05340fb417d82fa0bdc16f8e228be3) (ReplayFast.packedGroup 6 0x187e788827d13fe370a27ac62100a5124e6e084f51b35062e0cc80210baa2b3424985d5033200840c580bb016e2784211914106ca266c30f845f08ce09f434184531e8235a4740872f1e5d1a0e7938d671e3a39f48c48b7e892717540cc80210d06124c21189e08d07008460e8f28892706642ea8d6b03163d1c17a8021017609f42498e850a161d543868f3d0906117c2048b7f1e6119b601482e28c3f120c428844085c7066435d42dd85ba0b8c5648e368bef19fc88d45d585ea33e448d452ba1c60a42292c76b0f450bd60cc913c8017084404280830015066602980bb0b7e00840218cf90b76416c0cc8fd7123608aa010c4a500420bd2107c91b041d0bd625186ba85b309cc8a440ff85b23fb2076c0ed1d6a03fa0c5c2f505021aec253818a83ef07dc817418b83da0bd405d80bd0d76152405b8c370b1642242138c9b0316072c0f2821304e614aa17ac2f508db151c2a486ba85eb07b40e78fd11fb6053c0a482f5084e11b400d85250b150bd60e7805305e916de0f78b2e83db16fc2db418b83da062c292449398fe124a2dbc7031761124e38186b90e060a9415686db0dc21a0c33f8493039e3f6c142883904de0b241a4801b049a068a249c70320660aac33e891b13350d5630f83551c9e11347254465802e1dfa218c117005e158438687db0baa1d4c5bf849308620334232416f82de24c2216c7030a921abc2db85f7115625ca06bc2ad01ad077621690e082e31bcc10484ff10021f945fa8841026e19445818639097205c45d3807b0a6a2bd408b873e81df200c0ee80ee8caf184c08a88ca8c5743643d987330fae2de4076417982f21bf46044179950e1bdc5444177841205dc0bc42618b260982310c2a900c5180e83f87c2808f011c52245f997aa2eb45a944e98c9213a22f8cf7f1ee211347bd45df88a633aa2e7c0fd04fe042489545b994ee27c42718a7c81d73f7c07545ab8062303a174c2e915f916a62df80428b3f07fc05881ba8b0721a4527444594da32f4543420f855a111410789cd040e2aba2b8c4a5085115ae2a88042841f082410789ca8a0306c46f544c78b3e27e21c4d08d0cd907c61908a4c814b029426381f08147028c0f885a9071112d619b84b489cb3edc6ff84591f7513767d68d851f26403c75344db92163a6a25acde70969131e2638442896b321c4a3447185ee43c215ac2b508e23e3429d8f8a88e314cc29a8f8e82fb048c0be43658db245e206cc0d906c90f2e2a085aa871f14e429a85331d6d0d9650384e1157d0b1653983cb150d069647781a482fb0b1429840fb82fa39d407d8e8a828b051428041a5834a136c55c43518bce2eda095c7410fca43f46168bf481ff03fc09582051331085e54385b31515035e06b81fb85560dca095c0ff06a2277a034c069095504a61068b5881af014c06b84210b0e1624094812b04e617ec30382ab06e207ec05583bf002e027c1b2838f063614c419b85a283f728841558371077e005c5e287730d0a23e418d815109c9054e76e808d1bd504ae09480d70b12161c21082ab06e2014c00b82850256196483c8dfa825717ec30388ff0ad637ea094c0d704fa10842c140d7802e0d3c02982ab096a0dc41df857102a60c0c19982c1057e0af419b85b90ab20a9406b8957085205fc095842b09ba027c00b874503f611c40158531086a02f410b8128825702ac1a7812b21f22b1206bc01700a60aac1b883bf0ae2054c181833305820cdc2ac85d30812182c06b8ac48b731564142856b1bf6174c204860b0af21b3a0a9c5710556014c00b85b90636127c0a8815307d2442c35d8beb028a254c4c780648b7315c4029885f10b23064142457184fa15c42c1c05310bd15c623f827d05560a94029834f227a1374215885889cb263c21ccf611f623ebc78188171dbd0d960a8910a86ab114c2248e5686a3083446f42cd912a2242161c87709950a7e2ce88b08297052c3c6420189d613bc2788adc83f7161c23f85ce834b23bc502417b8da627220aac6ef0d49052e40584d3157504c632b8a44814324cc05089fa825b0e2c0a28888825724540d240f1849e15c43b28ae481bb0d4462c40d989be139450240d78dd615e434240a189c22a2a035c14906a9014e02980a10556010c251806a8143014c13f828104ea005c1b883730142153c32484a300860a942dc86050c02236c06b40a180a60dcc1b883bf04fe0a0413a801707ca180c2de82a50b7e16e430285f90c02236c06b84a50141035e1b9905b00c610a40398131057a075c0aa40a1880a035a029c0d9055601ac251828101420364155806b0c92153c8ff806701b20aac03584a7050209fc05082a10c92416c904859d0a9e40b48ff82750b5e005c06e84090846014c161812c81b30364251828104fe028409585bd0b72181406c864320b617e42df8603093a129c078884b0acd03c600b816d11e21a3c25b856714262b640784131922a18aa06cc12b0c0217e430285b9054a16f4050827f05020c74252831d0296054c00b872b059242142088b0901b2212c22082b88257028413f828104ea01ac32485af094e1c2482d831506ca0abc5c889a7053e12b42c140a18402153c13f828104ea16bc00b82cd094e028415082ab173a16ec35783d703f607840f181e50722127436f863f099a24e40958fc7090609940e784388143))) (q (q (ReplayFast.packedGroup 6 0x37606e84a70dc20ef436c83bb1632041405d82810d6605d648a8c8081bb061c2f284a70dc21b64055827d05021ad42528003012e2ba406e91eb05aa2f743ac8821032a349c6488175230a348206ec3bd077e0eec36e83170e5203720cac38f04aa158c903418784aa08ec1df83bb084e12941b881a282eb2c04690416f8016014a084c5fd1e363c5c34e8f18820f134c26c8a8a81f3063c1b4838a819f033c6aa8e831cfa147473440cf856e2e1c6b3908b1d7d029e75390f11ef50216156808520ce284c1624085855a061c4d940839e2a3d8c3328f6680df0a04156806f0836010a037c0170b760aa42a3800b055a09fc13a90110fc201bc49c8421182637d436e8a0d04f501be00584210219002e310800a80db140472840618c4a05ba005c00b00de04242088f2c801701b403781091d82065413f806100de03f4041808500ee002c6ce8db9055a0aa413a80171b8a36cc096837705be297c4d88a59147a1b9410380c1062a1ebc09991908017018403781091dce065413a806f02123b5403781091e2a0ddc00b806100de04246358083010a0a8c154812d14520ee403780fd00ee0ab452f8a291362296414486e5040e03043d787b30e82077c0ba81a70266002c4f54061882201bc07e8107021203e4041808500c2029c13a80ce814f089c90680a7132101860ca8427021203f4037806d056216bc13f8e7f1d823cb46e58f3b1daa14e401b8061011a08bc12087550eae0a2c38687610f8e404c2b283e715ea45fc2818498832b01bc07e8109083a44aa0a2c46308e901b60cb80fd0106041c14e80f9054644042ba85210a3e14548f082a923c6088c0378085040a439c1428195155601b400582191dca0b745ec8144843316bc10741958446049c0ca85d90ccd081620e8109020e03f415191e1010a020c07c91e300de08140ca82b8840b01bc2e789750629065e08480fd054603e40418275053a01cc23d885a832b088c093833f113a00aa073c1971be9033e79e84511b9501be15480cf136e0a8c06789bf0ca213bc1568b0d0dee26cc042808301f2041c07382190476005c48d884b069e042409f806f220214542ba87710c2a26d410290cb05ea41144d087ab100d033e042808301f2041c07382190476005c48d82ad161a212c1a78109043629bc37b82a3027e01bc88085150ee2299486587790fca299c32891b7019e121433a867b14e229a40ca8fee84370d8c1038a7b02be0ab458686ff010a020c07c810701ce086411d80171236212c1a78109054604fc03791010a2a1dc453a90cb0efa411444f87ab03060f3c4fc839903162a4210cc21914c229641b189b08433005c48d884b1552065c0fc90150b01039e425891b010a0d3c08c8083002e00ac80a80e704322a4453082a314de0ab458686f1137e081c1cc83cf0f560d3c4258a7b09de03f4083806f0b9a476c32783470562180c4aa89f8843302141a7884b1236046404180170056039c1568b0d01fa041c10c8a6714e213bc32882a3202a01bc52c85cd0b66086c4aa8914843719d437b91db104e21342f686650d4d08661568b0d0dee02141a7884b1236046404180170056039c1b189b709de1944102c9c112360ab4586884b01fa041c151901500de26c42e691db0f56201c4aa89a081cf005c48d884b069e039c29385190c79039e48d8f5b1096109c07380190cb60862073c91b069e3d6c102808510960464041802b01fa04242138285046e039c10d86492101086e48d8285046e0d3c348884b05aa0d1c18482190a6216341f1843b0802318c10d841d164e0c948278b8b0e4a199431b8833106a1d4c3e3861108163b3210cc4110af10816042834f1096246c08c808300563d6c07e8109084e029c012827104ea09b44628407040a15e45f1420593fa236a0c3ca6d14d629941048cd2827f0b041be411d8da60cdc16640e7984a2f141a540cb85e2240a04acf0701ce3c4404a86831df5025604a84031dfd025635280951d7a032c3aa87610aca105c787875d0e4e187c73c84191aca20fc3978733027e1bdc3298af917f5039e08e84191aca0a046e1861f1cf2315c6298403082e3bfc78780e70e65047608e82811b85047677d84551e19032e0658f0f0c3e39e420b84bb1df5032e30f8e790976142c77d84191ac9025604a87111e1d025608e82a3030e032c6b2811d052a3b4c143861f1cf2142c3aa876b054202542c9825d06ea3bcc18b8fcb0e520b8c45b40958c3e39e40658d650a72047414a8ed3050e315c62982a505460a8428583e50eaa3c443b5870d0b261a1412f8007012a02442d58c33040a3c1c3a6815f2362102477f418780a63c4208ec11d1aca032e0658dc30d9e187c27a8ee9062e3f2c4d6805305522e3208ec68f0e223c3c30f8e7918ae314c0c3873f01cf142c3aa870d0062086402e8bb5107e1cbc5bf91b101ce039437b865102be047441789ff22e904763f381df023a12ca0c3c61f1cf21c44787850b0eaa1c340188c5718a6370c14082731e223b4c2c980731dfe0f7402e8bb50e5e2dfc8d88187040a03240af874c8d1f1c44787861f1cf21a3c6b287330e7f01cc77f47338a72210c285472f8a7201742d5471188423c1a342c287052a1a12036c06d10e607ac8e846cf93fe3c42352c4a51c511a3e2118f068d0b1c44769461f84fe187a341c4531e19) (ReplayFast.packedGroup 6 0x15c1b48001005e024416a854117ed003604880690c26015c1b482d50d3e048c0ef809100ae0da4034805b0a9a03342f2800d08420ffa0b1c4211951003629d83770b260ba43c18fe504c200342c5855b0a590336034805701220b540668593070e06b2066c2d506d2024403480570d3e184c09181df0199048e20d805a819b09c416a83690122015c034853b04fa03346da408f8d3e14ec30983770b260ba41c38783103e20cc7f285b50c6a09842be800d0a59016e13e809100d2184c02b8369000200bc08a821f04fe0c3c16a8163056a06cc0d581b1036a3e2c09181431dba1cdc386805b1ede0f7402e856116fe2c5c3a9845f08661c647bb405b84fe3dfc1b48057036201a4000802f0122045410f827f05aa048c1e781431dba0c7c39d8be70e3e3ddc76483df011e016c38941b5835606c408a8bb28357184c01781151c0a37ac1a38bb307da077c0d587b90d36215420041b380ae01a434f827f061e058c15a80910c260da416a8271019a077c40b8db4819b1a7c06641ad903e46120b1c06900ae0da4000802f01220b540b1853b0d3e205c32b80cd036a09c46db416380d2015c1b48001005e024408a827f061e0c3416a849b0d760f9c0e781430e6e1f6c0b186a1131e195c25b85351ff213920b1c05701220da40348001005e0b5408a827f07ce050c39b878105d20ddc1388ee280d3015c1b48001005e024408a827f061e0b54034827d1c0e06c40d681b302c6126c35d8fbf1f7a050c4c78737096e2bba0b1ce070362058c7c741b3861e09fc03484211f6906b613e830d039d058e15a8bb280d309f40b1830f00d1058e13f830f0d76105402b8369000200bc0488115061a0b541a7827d0732073c0a187390f4a3ec435183ca80d301a422984591bd901a67c484571c05015e02b830f00d209f46ef4069861e015c0348f5508aa3daa034c30f00ae10547b3405783660b541b480910002058c0d6827f04ee015c187830d01561aec0348f5083670b541b480910002058c0d6827700ae06cc7a84277835a058c13f8fcd1ea506b613f81ad082a3d920d6c4150a76058c0558369000200bc048830d05aa12b41f18f6082c709fc0b1827d1bb9058e0b1827d1bad058e20a809106d2000416a905f00af114c646853b0c2600bc1c78881202e1a6434987b900ae1eea034c1cf07c9000613f8069000235cc1878d8f01220da4180830d05aa36240da86a1066e058c13b8d43019a14d46c684171b0d058e13f80691ae60c3c6c7809106d20b540d68d5c800302440348369061e0c3416a80011aea14ec6b8869d04fa34d469880350cad0006048806906d20c3416a81630c2614ec34f81df04fa00040668d3680031a7c29d86131a62205c31d80cd0cae20cc6998d3f000211343868d3d1a76105c20187191a82485c69c41df807a0e3a0d6c377080d058e034830f04fa351422c8d8a819b00d40d88656812b035c241409181220c0413f80951de23bbc20a84531dd50256180830f012a09fc06686a10d3e3c2a066c09106020da413f830f012a0c3420a80cd1e163be40da845504fa124a066c415019a114c13e81ac819b27fc0b1409186023bb4187830106d209fc04a8f0501223bd424d80cd1e12275c0b1c27d1b7d0336180830f012a0da413f80691e0a14ec6b081631e0102462298f0280af1dbc3d081fd0f020ba40c187f10c26045410f803d07b603341c085930ea6015c1d5855d0725015e02b80910e15033632983b702ba045410f803d07b61e743cf879b0f1e21040ef881315e22fa4066855d0bce163c14685d0880f2a8417444018f020ba21ffc2711db10f9e1f381b5036238021f3cddd03663da21f2c69d13f50f8e34e8656879f184c85e43cb943e31b41d743b994120aba1d9c213038d0eae318884717d10e660da81b11c05048e0d88035022a184c1bb8c15028501a6022827f06020c3c18684230822018c1dd827104fa0aa41e9841d10ea37ec442812300d1021e0058086871f0f2c1d943478a6a0d1a1b4c27d061a0da413f8301061e09c47238e271c3a0ddc6cd82271cc61aec0e786a1036e113c50781231cb10d1e350834686d30e3c22b830d06d10e3e186838f06d309f4187822706d20c046c9881704e236421c7c38f082a0c3422c8e5a871f0c3413e830f044e0da434f85af039e1aec5ff89fa870f1dac3c0861316090da613e830d06d20df671c84151c7d0da618684571b2d0d1e31d90a50f7d0cde6a98d631b1e1dbc6bf43258672067207dc0fb0fa50bfe03990ff085106860d08e11005e3562177ca2d20d90b7e17f8133038d0b76298858510e21ae2166c82510c10b163e085250755075e17d81150c263f9a08dc11b119d039e00b80e6803f007c0eb422384461b7a136c6e104d90476371811c85730d3c2ea42b78b7a15aa14ed05b0bb909a680f82688517005c479428980921cd2143c2d512c1075e00883fe8247048c0eb426d8c4e0e1a132c1db138d03be56580ef2341097e2b7847d1b9e06c4718406f8ce201ba012c265004909762cd85e2834300c401d8d4e8227044c20981a081db083486b80ec844f089c729825d1cce114c732425d84fe38541138b871ca5090681486bc844f105472f421b8bca2bd410cc81b0aae2a9a08fc11f12a108160a58438834f43fc0d141978bb617da0caca4113f1061e16b82ef0129)) (q (ReplayFast.packedGroup 6 0x114c5b6875b166615140e940398946003a013c3951169003e00784150071003e1de823f001e0eec013827d0292043c2298381088e33b21c0c23f070213b427583e9033e325435082f909ce0e4c5ee410f801e0eec13e8149070244d46464027801e043c1c08027077e0eac2048038875708fc668845319ad052611f8bd708a62f7a013c23f1736114c5d1400f877a003c11f838109da13ac5a68cc1196a1a742268ca3013e009c3aa87f509ce067c1f480bf1712012c1d540278e1a00e40878385004d043e01c810f07760ef400b823f0782345c58d83c917361124671809f07d2070c0e2814904410f2601c8381007a10346688aeb084a344a1e0c039047e114c2118b24877b00e400783c1077a00e21e0c10516990efe1c2900b11010ef608283bb801e08fc5b6845316c50eae3db8bbc807308fc6808cf70072114c65440398702106c20e8cfd09da13bc588849b080a33cc4b68cca801f003c11f8d0108b233da007c23f001e105466084210072348a007c4150842003c22b8cba801f00e4007810f88462c1a007c10f001e142c5de410f8eaa1c341fa802788123272007c02d070214ec27884ef081232741ee83f50ac2009c02e87cd18be1dd4138800118f6306c8f9821d0b2602348f78c3b07f2003c1ba860f021e0b4201cc409070200e411f845715d6335a1cccb5719ee11546544395a0160fd211fc23f00a50e4e3af87f8847f0a041c0827f071e09d40718b5718422f2c641808d0a860be411f81b719ed0e3e27884eb070f120453943838e1a1ee45534381870234b41c1816f16510e0e1c18be51a0a0e1c66e8403170e331a1c3c38f1a520e0c1c38be4871f10846824387a3120fd21c1d1bb07030e045f28b731a0a115c20a8cc687030e0c1c08cc6870b13c427783f6870734141c184171a510e0e1c18d0509e2142c3aa870d16fe100c66e438396520e0466384191a090e062298d1c84db1b6c136834886fb012c18d436b8902014a1b4c20b1fe90ba610f868105d10d96104815f0ca21bdc5f99167224620043fe805d10821f440af86510412459c09b86f7234a18e425c91230c2215fc01784310e410d1e4f489eb13da0e54772433ba28215e416e433794de31b454443259b62115c768400380060c9216ec00305b9018600180608643000c216429f80060a7a078c00301e10c6e0018ad48623000c5a2428980060a22187c00306210a76001829c861b000c33343038006295a093c003024d0c0600185a285d3000c21e40f7800603da0cec00303390b5e00188aa80bf000c02f42c98006208a15ac00310e50a660018870851b000c2874277800621ba130c0030c390956001852e844f000c34a42218006175a090c0030241087e00186ea83f3000c0fc41fb80a60a12051c33b052a028a0d3d07300a200440d341f1856207be316813301b9079e32f84fa81c3000c5e0802301c1077e03990c523c906d610585cb019218ac29141098212292a0d9c6db11c506b6164904a823b07f45f8411b80060c0c092811d0362046c19a827504e606cc0d681b50fc208b468a838507061bac0fc8c370792152c239846f1bf506d600185fb0e921dca0d9c30318aa181c1ea87e113020aba08dc30302360f541b541b187a60dca0d6c00304c60a6441c411b93aa046c2fd87e083570d8c7f0417596f61aea0a9c6410c8e14c2091c5df1f42111c7d740dd8636000418c40cd86fa027604e8e4708a6390a04ec09d1c8a09fc70680cd1a96142c3ae855701ba0274722827f1c1a03346a582811b2e16bc71f8e43089e142c3ab87c70eaa1c3429c84031c762dfc54d8733176a172c870903b093103763df8e38819b38fc20c82811b2e38e422a8e42813b108471f409785d60b5c1768e0881030d845c940778cca089a001c00300ee0d9406e8081077a079c0f783bb039605d203bc2810007020404b8077171e020404b80772086000c37486d900a6106c30640978102000c587800b083e025c0058b18812f014c4974081882a000a02dc65308ed000e001805b15520204048c043055a014a040c28116861154638405b8102024400183bd0782016c04b894880b70efc1dd8aed013a016c1b5409d84e209f404e827104fa2e0c22b8c931856313c1bb8255077a0efc0f8409d84aa0ef41df8b47167e2cec5a1832106ee293204bc0ab019a0a12040c09100060954040809702a62ba404e803f0245054e36c86e10d6a0ef413e8271168e2cfc5b58b7123f22cea091c0dd168e2d9c59f8b6b16e20a1417c85630c26095c4ac8afe8103000c1de83c101560204066d20b0bf10206001809108ae02ac14286d90dc21ad412a83bd077634846958c93122a16dc3c38c4f010220b45c140918842268c048825504760f041dd80cd15c60aba066c4272085024605580dd04fa0272036c00100a1018603183d310e9015e207800120e6005402b811d23ea004c2a6822104e2108462a806905560a841ea83d30fc243dc2878061186a337c52b83ac80d300041b94057801a15342c5800113de108483980110f52088411687e1002601441b791c303e61dc42208dfa801b07ec000c05b0836015c0008069001a09fc186827d00d90006034800d00b609fc00081230199000602d841b04fa000402e83dd00d200341b4802f0122045410f827f05aa2c5c1388152819b103c7b7406980d2) (ReplayFast.packedGroup 6 0xcdc1bc82a90e0a0a84546898b206628dc06c8a830e3a29821bcc34f05560cda19cc6f319610c6e4fc8a6f15222a242e282a6839f02ac0e74311854228da175c3a320cd00063cc8837050a04cc3f189b900020ac462142db831e0af442e42cf8a3e0c0426841ad8a8614fc7da40fd81fa06b204ec2f105d60272165c16121390b262e681488583217c8ff8066851b132c26481eb200107562c38966833b09ac1c6414b8bf6003a0a3c0cd1dca0bc416d8e72824f1abc1c74109854209bc0fd410780a60ab447b410185820372078c5b30bd619941bc40d982c245b201ec6d30db61b8c8ce828c806700fc019403b807a00ec5ba4099959a41244cd408f81fa0b22044c191077501d608383111509011e044841d0756013406c8017008e09f404484a3080a023c252809900ea1ab40e5821306e20dcc0a3836c811f011c13e808909461294459821307aa1a5c01082a1011d036605d8088811f03c41b38333011d011e2518415083a0674252827d0526022420d804709360364171814a81eb0b2c57d82ce81b3396c79c8fa91b0a3eb40ea8fb0811309f404484a5083a128c0844089811203f407a4089809a02fc0448beb0502118400b84050946126c252913d12a6107420a898f01b103d62028415009a106c2518571020203d400b831d01ba049c05c82a9016a22cc48e837082131054079849b009a011c20a841b080a06941de80bf0502022406cc3950731023e0268405083610542b88099002e0fbc24d80470e862d3c82480d9080a106c20a85711936023c023849b002e0fbc0268099169e4124139810906920a045e241098e860d4c14080210211023e023849b082a005c20283ef009a106c2b88099169e06c40268571077e0dbc19c808f18aa0c6a047d0490e8609cc14080210296023a1dfc04d0ae2026400b83bf1936245c0e543bfa09215c43a180d984e6069406c83bd81c6137206cc053011d026607a809911a5023e3a180d91cb63d847d68fb11dbe023c78142d387aa1c220ebc31d01ba049c19a82d281b33d947828ee11cba3ed40eb8fa0808f12940268405050209f400b83bd01ea040405d80b50552128c35d804706e6248c4598371096a0372023c475063a036448d8046877b005c02683bd077e2fac24d8952877f0ef424d85ac877b005c20a8405013e118444288bb07771054202849b07de125458982c2872b3d847d48ea71f6218441ca43ab894a326a1cccf9b1d5e3efc7dc8e631b123da41ee805d05f2045c01d870e872b218441d875f20c21edc6a8439385aa1d421c2cf610d3e3eba0a3cb81057e051a0cec4a5135d03c60ce819101e102ce05983931c6902ce13f83951b2a0e4c71a805304ea38640468e2f01c60e146a488671c1638c412f80b30e5a11543ae8e2d0a16105c7194393872a0e4c6ca84571c590e16717816f07090e5671883931c5a0a042298e3487271054717438f8d62087a1c2c4191c5a38d41c28b871c150e1620c8e2d08ae09f46ca4383869e03a413e8355a0b6246a18cc0170c86192c2e9413d8e021bcc50540cb869e032c213841b0345032e303834f070607d4425856d054a182442982d50bf6180400b819f0b12106c4908151063212740e7827d01960c541a083011672177c6bc83550a7e3de40b9813c8633212c1a789af06320d041808dfa87070aac48d4381833240ca147c257051d0d461058bc681d703ac565431189be29fa186d04710ed0c2e37d836880bf07140e1805f002e02dc262430588a63a9a018c0311a990b9e09185f085b327a45128a470f620b5e4be82a904f5098645b826113da0e6c52c426187420b9a11fc86b04a1032e7d58eab1e7a39747bf80cb1b0d074e11f81d3039e0c2c113423f8c46084c38290370b2e0c148a382d083a70b645b488bb0c46074c1868213044f0dcc0c54201818e03b20e9c305031506fe35786b106420c42002c00506a106de002881c82c700143184149800a476a087c005101900e6002871a804f2ce41aa82f7037d003e2a482610a61001600280271996003c20a8c9c801f0014013800f170e2f0a013c00f08122f2c01c8b871951003e13e810e800b001400780270292108c58a4149800a00e40078caf021e09f45e883830709003e24e800e804f003c11380058072001400781b723721f743b680051952058c21181d2800b00143dc870d0fb646e40a4400589da13bc013848f091a001428283ec804f1f743b6802702930fd40a4838507022bda013c7dd0eda0e140138201162210845904201804e0526211842719f9043e100838f00a60524087845708aa345a113c49d19e508060a483eb073106de2538b88829306dc08784ef09d6052450c8201090202c44ce41498292073a0dbc00f094632a20a4c00f036e043c204800f029212a464e4149801e05240dbc4a919510526007823f029215241ca87cd0ebe06dc66083930bfe328c8ff86af0d62005c1138b1d238a2ee423482d6872b0e142128b06836f08fc00790530cde2ef20a4c23f036e052466041b7847e32ec1fa87c90fee0e4c0db8ca28727113c65a41b78c0a003c2a784ed09d647fc3488cb518f606dc273414999760fd43e6875f0a6605244648bbc8703129c007423f8952003a0e9c3f5070a2c820a4d053001d043e007810f094e2cb2087c00f021e1f7c8dc849d16b9043e01c8b4d16c6)))) (q (q (q (ReplayFast.packedGroup 6 0x75c1a3404380860ab415b806f020e170c1548c5506e20374384891e81230a041548c1322e62452037c091080a024420a800f001615c40218281033201b407180f3095a088426e4043855a010a007c00f023a0aa4037412381761932007c28108420aa4007891b0836159a007c4210a8e002c13a82ad023a3d6c2dd827f002e003c093831d062e04943f09011050204346098939052d003e00b86d30ad2003c10a411d855a08f2074c35b023902861d3819c8113164c3de40758142012c03a8cf90392084c382802105520aac2d4873118fe19fc0c480950cfa22ec1198123127901d6050804b0332062c89e83728097028402581a909be01d40c884f3148a02244dd80c186c20362044c1910426072c044851b012a03a410b82811e3102260c884f3148a0e7428d920f14b9012e05080c1033606a426f8075011229ac37a89871426012c23f8a73019205d2025c1a909be29dc0d484df0336261c0508a6b00ea02240608a13002e082c0958197019229cc0638a330fde0fcc3a289bb01b21bd4025869d0661065e37a898702eb416c05583688257284c06c8191092a29ac2bd81d50b0e16243448241111e1c6453b919d0ca2221c5d4404b937629ac37a8191009604ac0ba83ef03ca06ac120404b910e480c61a91c90d1a311c02582248257036453589bb1426065c09587ae8097157c82d8c470096480c1b881d08183066c0d484df14d6261c1058a4501821b1436680d8818306a4050819b09be01d40448131148a29ac37a898704161b9c556884908b223b41528a32811329ac4c3820b042e2a1c0448a45026243b436385f501b102265438217130e005c0a880d914d6082c4dd8a13018206d486c87af14e61b1c2e687e5146609ac06f85ad239210dc44388490c5a022425541a9814201d40cd81a90372072610981910a3602540e541b9835206442798a4b0426125428d90370396451c13e82730da230d426684a1072506a64c68a8b14e206a44e08a71036f0d8c06c41a9841a44120cdc075096202820bac19101b2065c3d787ad0fca20dc13591c9121e1a9c31686e7148a05440e480470955028605081d3044224d40ba898711d2066c53589bb037242ec0d483a10b32480c52280d914660ac415e80c7036e294a0dcc9bb14d605d44c380b111d213dc543910921de076c3d98747037204ec522864900a61aea0cdc22103a624d40ba868104c905d615489bb03fa05d413a82ad150e29ac37f89bb01b2284c134819b0367002c1b581b284d329ac7f78df504d642ec5af417594d626ec0fe80d9142605d40cd8fef21b609ac38c87e91bea1ed485d8196833729cc1568a8714d61bfc4dd819b21760f343d787b30fca1f5c1358b99085644dc1518a3282eb284c06c8a6b13760ab447a848101aa06ac13487af0fca09ac5cc843502e909ae24291b714ed010e251804284cb014c398422193ea074e270894f0d0226840e9820912d627dc5f988090f6a0364854873113d9074e2df89a100a627dc2d78209115a24ac00580d5090206ac00c902903670a04609419d8de6099480241938c92036456b80170c96190c2988319055a18b42868221134a0a1c40087fd0ffe202442087eb106e1ed423b91a50d8a194c2dc819307a229c20c9c9a5002e18b427d86a90b5e24540d9819d032609ac0e982bd101d074e0ce917303a60af40c0842b09822942143c9a509fd08864fa8a6b151629dc1d2865106a1043e420810e816b474c5848939016a0432102c8971709025604a815106e5025605d84a5094e127c13e82ab00861aec1e181c5228e005c0e180b704420a241b6806b02a201241b78581064e21dc16180950ae21f8413982a705920b141ba8d15050e0812162c0751ec23a9c76f8f9f05f20b12164c07507090a9e7da8fb1089a3e8a147c2c90ff9074e345889a83671b440d9400383d6000a052c301014906ae28a828e833b1a2c0ce403f8332074a018c03f0061065e10381aa822716ec0cb401f803a007a045c08b022500162f48004853f149c14f418d831a13e2134c3c304d105f600b817c825b005c096428f8a421dc2101c7cb0a52209c0559045225a0a1206cc0011511024e5b790ec8003036404985c5152227e41018a61051e0a9c54680010552262a000c67503060e7c37990e50cc613f484e80ab0b5e29247fd837f0ffa1ffc12b8000854f0aac147ca6f01b2024c2e28a91054e27e2101c0d90126171454889f904060a9c5374203840628dc06c80930b8a240447e82a913160b2c1558a8c8407024c06c82a10635024e06c89f9051e0bac53780930b32098c2638cbd211e0e84524911d1095024e175809304060aba175c2031316024c1758a8c84070aa4537809301b227e4101828f066e09a43d98805095d0cde154834f1236212c188ccd9223a196c32c8490851f29840498a8d051e29bc154898b05d703644fc87b106210a3e06c89f9072e419a049c0d913f20ab44c582ab14de1c040498a61072e12fc874423b8d021dea06cc0d9152208ec546828f05520a844c58a37041a1fb2147c0d9152229bc175823b051e0abc53780d91522121c3ec8b6505b6212a147c0bb06aa0cda11dc2ad1316083406c8a9106721ff482282ab14de0de415284870fb228dc5b283a3018e29244258795057a08ec147905885d70bac52440d9920223f415c818b0332) (ReplayFast.packedGroup 6 0x34f422c8d84800f003c00080e3000e06b4117886317a61d54004805500ba3b2c0b987811e5a3e64126833305fa0c7c0a08efc800f000400780e30086007c3ae872700fa001c02e8f951bde3e5c29988451ead007e117801f1149048e000811d001e04367558da508b23a9a07fc11d0002003c25280d501fe0b54878896281ff0004005811d094a0a8c0868c1302460bfc0078001001603fc06a80e312c6409c845832482470954118411d80160004609811d01aa01448e8806d04e2003c03a812300023ce425689711341048e2548307087104761f5810b8002003c42f410587d6413c29e853700863eca000c1050552003c000841518aa246c566410786ba215a078c2d9148903a600c86ba80030004007913c8177170468740018176041c074810b0002047415489ed0246049c4d987630ffa1fac27189a7090229942e5850701e229a43c48914824f00044d988e111ca038c1b28a66824726cc3b188011082138c4258a4f1872194c61882b103de11da08ec2a914e1042e1e183a9020e000405d810b074a21944d0410b820e000405d8b3d20f62682083c2a914d602ec0748a13134e0ab4083821721b1041e2e58386817702ec82d40ff89b6010c5a540d184e208e448a812d02fa0e3412480d081ef14cc75540eb894a035200ec01d14220b42074c2ad0049035603a8f7a81a743843ea909c81a3255c15740b980322b3205ac09518a1021e00d8013010d029e4d583c512dd024606f80fe80a714fc4ad403b8076383a025c0c901d9010e20d84210172152402182c1016a014c00b840f206a30dc11687e12166129c16a8091075a06ac0fb81e503e60df402580a68087106c210860110be0aac02140cf81962782021c043016e1274207841b084217ec25388bb08f60b9c44288768087161c05c80b5002e109c20d854917d6010c3d48b2303460d3c0c940b9802e02e4190866b12d502e600b841b0842152405c8705037e40d461b885f0ad20b9c081809f060502e605a8017081e106c21081bf045a217c157919b012102d600782ad081e106c2108549186e08b4560885f012340bc173408589c23a5a038c65306b611da037c6f309be257a033c6bf0d8e17ca032cfad15ea3e4a021c607029500964de8a8700ca2a3c033918b100221043a0804301b21bcc01289891aae291c2b98a5f062629543298c3906b603a40f8866880cf26f44fb806714da03645438065151e00944c4836302e229e2033ca8700ca2a3c37980251312084c4de8067148e054403a806f14be0ed41508a35018e3a5c05581c703022b8453c406f80ce291c0a88075004a2a1c0328a8f0de62624150887b146a02ac74c4067950e03644de8065151e18cc1968a7880cb26f453c8065166200944c48a8701b205e410684b9166a18a431682e280cb0b5406c869100ca00944c48a87159620043f2820d14f22cd409b863917ea14d485f881915e901960128989150e036456587ff207a01d410682b9161a27dc11d80b1150203ac0c281730375009601283c300872c3403a8444804b0aa4536401f8cde142c7d940118022006c12286aa803b149c163826e8033014c007c019055a009413a849d001e27443a59209173a471c15182a90e120a6432e804304a20d0c00e801f017623ec07b401f855a003c4e880190a9e0a8c5ce804304a2015490482d5093a471c8ff801f0016416c4c7827f01c6130c6c0844a80870ab400789d1008600943a5801924122e741548709053219740d784a70812120400585af0232346c05c905b04fe05b448a8084801f010c0128019093a120400f800f0016038c154864904462ee448d822b0506033a012c019055a007c007800b0246010c15480170852153c24e830f173a1c243a59209205a47fc16a8299004a471c14f88af00e2263c1a28309014d007e00582ad082a006425482811276005c0078925061e48240cd80911ec10066156801f082a154400c8043001e170c033812300c9019e04180d880cb002c20a8090803f09fc156801913a20aa400f902d0b8616743a58709043e197400c82ad003e40b4007804313a20aa415185af00de1adc068401f8086003c2a982ad0032274400f82a3049e002c033401f816a0a8c02182a900320ab43848553003e274412e82510022034c0b3819b01aa0d0410f806504da09ec108859081ab3f2c18b827a81a33f2c18b820e816b003c2a9804300320aa4037c00b01c6033c48d819b00cb0c7465b815100c9019e15480b4803f0ab400c874b035e010c007800b06d60aa400f806700de03448ff8553016b038c05a40d1801e002c154804301c600942a980b59096033a037c2ad0aa21424449406780860064005800f06d6007c15481b304ea0a0408690510696036436d8391122a020a00fc36b001e002c15682e50a12474c214401980ce120400b80d50356006487d801f23ca0a8c15481df080a010c0058281021a159c36b884a80cf16ec15485c10086003c005806f002e0a0403384411772004c24d84290ace02d4425406780de002c1408c1304fe010c154819921b6019c1f880d1094a44e2068c91b0b22069479c406f855206644d382ad0b5e01bc1518b0d05de284a037c04321f6085400b8409082a16ec00782810456230c0688c4508822ee436a82e92052127c00c817b0216010c12f82a9033207e413f8169067e)) (q (ReplayFast.packedGroup 6 0x6435d8c7f228244f4322863f0086002c1b9836f05421c142cb810307a6049c001803100aa00341fe80e0801b001c13e83fd00e603ea001c36f06e60f4c1508003049609dc0159147017d002e003818b00321aec89e827304fa02ac005801b0046026c04f84f901ce436c231801f1492069401289e905ae28f452287b1126e04bc512400b831602fa004c5b3075d001e00480070016006442c40098096002400c871900160a12004c00d001210fc0438009054a285c00381a28013001c00c800903462e7c01b82ab054a015c1c184290c16246c07b8089016213a400e4007882a001a02bc0570016006420a899e80af02e4005c0090015015604a90030239002e025800b05560d3c03a805701560a941d48055090e04a4065405594d605b404b400b80160aac15280570156012c00ec0f7142604f40768001025a032454c400b8032011c0d1800b00d603fc4cd400b808e09cc13e800b093a007405b801900960c344cd401d84e609f402381a3173e002c02182a50032012c214860b01d608fc2d3899a8017007400c85e508ea05c40058e871cfa39b402a8e7a801717948788f2b00163c4a0b8cf2921e23a120b6ca9d0156015c1858ae706d1032606480c7153e2a7443289c282c71664068400f82c600e4551800f0ed105a61d88bf30d920e2208ec4f90239056e1ae8cbc82b3133c067405383fe014a05dc2370175054e00380d081231784048400383c6000a0a5c0190e61022e16a8590806b00d404541458a2e0512095cca71d69029e05389ba821f091c06840818dce291202dc763100221043c786f906b605745fd805b03e2473203bc6ef0ca2043c040404b88fe001a01dc077016500ce019803b1d020bb4746403b85ee0bc478b40339c9e384c04e80b2806331fc095401d806600c401d4017802e0072000c0010095029e00080a6828f005c0a94145802e0b3a084c0010211050600b836c827f00040fd412d80020802095c0170675038600080e0824f005c16e4123802e2442090c00107710186000806081db0004076411d802e2b7a086c0011151042e0008b94820b000445140ff80020fa207bc001125103ce00b86ac81d700045f540d78002303205fc001017d034600082ae8057005c01540cf800225ea065c0011305026600b8530812f00044c3408f800225ba03ec001131901ce000848280df048405a406d9ae201b469a801908b235ca036c2811ae6011c6b884531ad901761af80d880af011c00c81ed0e0621f402b896b0d02026400c82ab132e1aea02bc2ab06e6011600c913c806f1824003402d828a007a004c423000f00dc003804301a2002401682ab054a03cc04180ab008a035c18e4045855a289451f8a4b12fa031c105806f148900b60f680068013017403e8045001200b402b8007008601d400c85e51ec23a9c7d7800b1f61017600384a501aa01b42ef809f00b901b600c80751f5d01760248019055a02fc04a80ce806f106c003402d806e00b46ac4057803201141428007008601b41494007800e01d47d64007854a001c03e80cb08b203ac02b80190af6034402e88c90eae1f1c04b4065838a070c04740078af6006407580cb01a201742f2800709761d5c22987c70b423b3c039806481d703440758019021903ae00380d1060a032a071c30501a9032e068801901963aaa068c27d0089032e06880d50452006407580cb1cb9034611480d100323aac02e8b9f00323b442f282190b41034600c8f971d56017410d40cb8032017475580cb09463ed2065c0190bca1edc43c875701aa1f1c57a84051f2d025e06a85e5080a0192004c4270011020e00c885e80db03cc08d893e80bb14e407b40578032090a004c045054a00642f2807d00ae0fac759825908ae0c8c25d87570f8e002202bc41d01a9002657a85a10011011603e804500ae10740654057808a01f402b80510195015e02b806d00ea3ce202bc06d00ae0114152807d012e09c46b78f631dae00b429980d9043a02342c980830612414c24e8eed019a3d7c08a817307c2186c8208ec300e63d5c02e81bc812f0aac02b817f00da0064496895707062454667884a808b01b402b8019125a255c15282ad1e7a0aac1388f651dc20114071823702fe08d406c88dd0612414c782838d012e0342071c0510e55011600c805700da3d9479e804523ce3ed446e88be808b01b402b80191e7a011446e80d8808b015c03682710032255c156892d1e7a0aac0bf8045233a3b847b2830920a63c1404bc55506ee0d241ac4045846e01147b280d901a22c2c46e406d803201b442f40578032015c04b40cb88ae035204bc2a5084e069c138841b008615342c382a5084e288400b81a30f8a04fc0ea82ab003244ac47d80cb122a2572044c1951341002e803800b0eb61444166407d80ea37da029c0b122bd007e0a3809701660bdc1708e70801f05640ad871680171a7c0294007808e0352000c00f000e002c000827d00fa3562007c0070002007c06a827d001e474c2078b870002038c735851d1d51003e003827d003e003c000807d803e2e1c06a400f8002003c06a810501c63a7402e827880ab1a7c044401f808e001a004cf9700e63b42003c00b001e000407182a301fe048c0038e5d1a9e14fc84588631c2e01740398e54800f042c20281230002002c08e80ff03420a8c00780071b0e) (ReplayFast.packedGroup 6 0x42200bc4a50032129c2ac837305420dbc24f823109f200c41288017097a0d34091898f0db601042644017824a005c017c0b5027d006e008801b05420dca00dc01100260f54109802900320254142800906de053c0e68df308ca1694051400b88de002a008c02900560044252801b002607d4376802501b200bc0328919011e19544d589bb014e26c41068bf30cc20a3a017c075111500462538031005200ac00d84a5054200040198019026615647e5812500220a14418826704c61b744f28157006a0d7408f802e806b009463683d913750046139814101ea00f4008403380861084149402f8002419c556401b80360a8424f84a5094e00640188fcb05e6022c0928049050a02e44c78205051a0d4a00dc4a5094e00c40458049003500ae25380e88053014484980090852002c13f80092126014421491570a2e414c13e8031005e11ac01980b9123600a4015403384fa013c03483d3031a0ad40e48442805f014413f827d10b100ae5e78187017100a66338df30d0d009e18889b0803f0a8451c401b86e6246c05c400d800201740188151069e0ae44258007001a004c00d834b02321b8c02b8027006e018c32589e48037004c0a8800700320a6c14a803300360d0406e801f04fa00a200dc24517f20d2415f8141106208d401580f3015208dc1808098800f05940b381410aa900065358075000200d44d9801b085629c4017802501964274401882b0ffa1fac10680d90b66001c534867321ea13ec0ec85ef0cca05da01ac02514e200bc01a401b94e2006c534802501964274401882b0ffa1f440ee87cb14ca01ac515401b94e200e4003ca71003627b401280cb213a200c41580070f9628ac2cc8151182100e60178025006b00642d98e62805f26cc06c8001004a032c84e88010fca00bc4a64001803600044f6402f87e600bc099801b13da0094065909d100620ac3ff87cf14e216cc3e58a2b18ba10ac0e7845c805f006c4f68025019642743fe87d1041a036437b8a650b96034c215800b03ba054c53485990aee296453881490cea16cc0f385ea80370094065909d10062b0c00d805314c9006e01a8a5903060094065909d0ffe40f42cf81330f6228ac0cf8105005e29a40038261122a1f3c40087e501b2006c215843508b60fac01c8a4f00b626ca01cc0df007201348fb809908da02ea026c03901be119c21080bb0132091c14540398c82040200dc5e101be044c23c8c5d0122006c1f983fd0176160c0a38101013100be4708025019623943d88a2b006a296484e87fd0fd6440c21586c10306200c56187ff207a20043f280d90dee014c12d804d0b3e10bc532802f018a045c62e81bd07e6253201ac02501964274401882b15861ffc81e80d90dee23844728035059630d45158a6900aa0614029825b009a167c53280c5018600e430c842b00d500e601786770cf2019c2bf85130e9e1c8c38b813500fd001e01280cb041a036437b88e111ca016452c800714d201c484e87fd0ffe40f403989ed107a06140f480af015a00240368c89007101ce01280cb00b229640038a69002608348a9894314e101c602c8a59000e29a400984d709aa27b48a98a7080b3009406c86f7019601c44f68183138d00e6072803902d6044402c407181960834012807520c61ffc41b859514e2000601280cb041a03644d982b9031603bc000815f14cd00d612b80cb004a098c0388a2a800303640658035069e1bf48e6807900f623844728209025600040b480c314ce194409b9167022e349201ac0cb069e1bf48e6916d100221043fe80e500f208341b880d902662384472834f00d20dcc16a803500721b2c1da8fe914b218b460340718a5645b2035c5e101be185c7f6401f862a007c0184065818200c2031c475063a00c2030d18b0ffe20dc81e87fd0f32138c33a839f09fa1f8c09c89b903e200c202bc0db02820532018c2d700ae004c0188061149500c603187051492009402b8a4511ae23544d6876302c228f4018871d0702290a031c0571449018602b8a25148a08343f6802480af0a8413d40058d86194c1db909d0ffe20dc40088410f1e1d043fe86fd06b62fec5dd8c3100e22fa4309811500f615fc7f987690ece1cf44128785028618ec15d8005195901562be85c915a101360588084808f1a040a54041886a002a004c009084610740b7885e80130024031841d0846035413e804701fa019402080b308e23c52020c42304fa011c07e8065083a035404e90f08013002420e84230032104407e804100c2221417340098032108c20e827d008e0f0c06a84bb0eb61e9c03a80fd004a3ce47d78f61033e019404e8008809706648a08c7f078e1c14109867d014a0732023c04702de038c755403784ce122a003c00702c500ce003810e8063001c0784025800e0092016c00705a5009e00381208047001c0bc401d800e085a00dc00702190056003822c8027001c068400d800e1c22005c00700e5000e00c913d0016000c009827d0092003400c9141002a0dcc3828303009a009a005c0ab04fa000c02480bd001a069400a83730542002a00ac0ab04fa000c02480bd001a013400a913900360f5c150827303c237d401681a50015006e89c891b174201d4019400d80321a0435d913d0e6212741b9891b2392313400f8ba08017001c0128a2505ae094c5224003800e))) (q (q (ReplayFast.packedGroup 5 0x243c00d81550c5a03741588bfb0f2220ac8ef800c8037194c01286f1109a05242e6800c801f002c001800100322a2c00989fb00ea007c03e8025213a1ff48228809120a242406b801b14c60ed400b80050b9a031c12987150522213c63b808d00f6003a00fc02500fa2414484801b14c600340c0909d100620ac3fe90450dfa094c14891df0156095c1bd83b3050a1a1c4ff401b85960032009c003002601f40128a8b00021ec400f401785420002009c0250de216cc000800b01ae004c0128097054200563f6800480272054006400984060012000c0090016000410381b7004a01d483188090f6a42840004009801200c40058001040e000c012801d1516025c03a8c3f0026024c4fa8887031e0b6c131838b06ae294c15890d90a460574364832e8013002c00082070006009416a8075001200745458131012500260ad80008007002c02280310006089c000835d004a1bfc03a8ce90382041c05880968007002c022806501b2000c0188047001204ec4f989f1027627d43b187fd0f32035c00c8b35065218b417d8b2b17910026005804500ca036401180030062006400480cd002a2cac005804500ca03640118031002e0e6c4fa84b913e1005e52d8cf114b9005606680d7003218b4909859713e20e6c52d40038e0a011467c821306de00641718003007e18fc3229141053a049a006c2a10009002e00682a10015003600a8001137601d465e834f001a212c48d89a1074a0e5c01389c0802b000483389ba8017006400289bb0016009404780030f622684010804b10b1002e01289bb001600142e687071381004613e827101f221ea005c20d0412023a002ca330026033c00589e7000a00c400880a1147100464d5800b13ce011c51884d7000a00c406c81590655001600c8005227a28e2002c2d501b2002c4f380cf041a0094271806114520c4c51380051355002e4d580d90ec62004420800b00ca004451c80030cd9004601880d918c228ba005c0cf004a26ac06c87630ffe20dc00c820d119a23440a882f500b628e451380750e0e16cc1b386c70b8e17241fd84970b62431c31686650c5e28bc4d7803b1ba21d4c09b873711410026004840900161294085808280170064252800900be217a004c031005200640158011094e006c27c849f06e606c41b7802d054200240f581f3066a0cf4037800b050a47240a2826e8013004400d8373093e129c01580290062002400a80330016049408d802e8017263c25e40098022006c1b781b106e6127c11884a7005600640048029006215c400b851f0a42196c019898f097a049445c8d15016a15e4142800b17d900ce27c91c90216) (ReplayFast.packedGroup 2 0x361098097004a1bc406b8019031e0a84189801d000a00c4040806523be408c1018829015608a4138878b05be0ac482c40098016000c000800f002627d406c809701ae0064012800d05660a840088008801b084c04b80250de2035c0a8801d001a0a8485691450009003603a801d02a2294c01286f114ba)) (q (ReplayFast.packedGroup 1 0x4c4fa800f0006002c06c8009001a0a844878097004a1bc4002801102a20d9c244801d000e1b4c8a687768023009400285cd14ba0ed4018807714ed) (ReplayFast.packedGroup 0 0x4a002c06b800f0002005c00a40018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26493 : (runProg 6 (evenMask 217) (s26493,get4 s26493 0) p26493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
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
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h40 h84 h86 h88 h94 h100 h106 h108 h110
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26493 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z761 15),Z5104,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1817 u107 107),Z6270,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u88 Z2898 88),(R Z7032 u110 110),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R Z4036 u112 112),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5304 u20 20) u84 84),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u100 Z2063 100),(R (R Z6506 u40 40) u94 94),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3153 127),(R Z7234 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4247 u20 20) u84 84) u124 124),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1316,Z5982,Z1316,Z1316⟩,⟨(R u49 Z2509 49),(R Z6647 u40 40),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R Z7612 u40 40),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z618,(R (R Z4772 u20 20) u84 84),Z618,Z618⟩,⟨Z1471,Z6122,Z1471,Z1471⟩,⟨(R Z2669 u20 20),(R Z6856 u40 40),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3553,(R Z7753 u40 40),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3813,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5191,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z6323 u40 40),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u113 Z2946 113),(R Z7096 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4100 u76 76) u107 107),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5509,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2172 106),Z6538,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3196,(R Z7268 u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z434 65),(R Z4408 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z6019,Z1343,Z1343⟩,⟨(R u113 Z2531 113),Z6702,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3351,(R Z7645 u40 40),Z3351,Z3351⟩⟩,⟨⟨Z676,(R (R (R Z4904 u20 20) u76 76) u84 84),Z676,Z676⟩,⟨Z1512,Z6162,Z1512,Z1512⟩,⟨(R u113 Z2733 113),Z6907,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3596,(R Z7801 u40 40),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),(R (R Z5227 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1920 u102 102),Z6416,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2998,(R Z7122 u94 94),Z2998,Z2998⟩⟩,⟨⟨Z300,(R Z4174 u112 112),Z300,Z300⟩,⟨Z1265,Z5587,Z1265,Z1265⟩,⟨Z2319,Z6563,Z2319,Z2319⟩,⟨(R u63 Z3233 63),(R Z7336 u40 40),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4548 u124 124),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1382,Z6052,Z1382,Z1382⟩,⟨(R u49 Z2549 49),Z6728,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3434,(R Z7682 u110 110),Z3434,Z3434⟩⟩,⟨⟨Z697,(R (R (R Z4936 u20 20) u76 76) u84 84),Z697,Z697⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6198,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u86 Z2797 86),Z6969,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3639,Z7852,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1048 u22 22),(R (R (R Z5256 u20 20) u84 84) u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1989,Z6456,Z1989,Z1989⟩,⟨Z3080,(R Z7159 u110 110),Z3080,Z3080⟩⟩,⟨⟨Z349,(R (R Z4209 u20 20) u84 84),Z349,Z349⟩,⟨Z1294,(R (R Z5853 u107 107) u112 112),Z1294,Z1294⟩,⟨(R u38 Z2363 38),(R Z6604 u40 40),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3256 127),(R Z7472 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4710 u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1410,(R Z6086 u110 110),Z1410,Z1410⟩,⟨(R u49 Z2597 49),(R Z6811 u40 40),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R (R (R Z7714 u40 40) u94 94) u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5010 u76 76) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6228,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2852 127),Z6993,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3764,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),Z5127,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6282,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u88 Z2904 88),Z7040,(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨Z194,(R Z4052 u76 76),Z194,Z194⟩,⟨Z1141,(R (R (R (R Z5308 u20 20) u84 84) u112 112) u124 124),Z1141,Z1141⟩,⟨Z2096,(R (R Z6517 u94 94) u110 110),Z2096,Z2096⟩,⟨(R u127 Z3164 127),(R Z7238 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4251 u20 20) u84 84),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1323,Z5992,Z1323,Z1323⟩,⟨(R u49 Z2514 49),(R Z6658 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z7619 u110 110),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4781 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1493,Z6131,Z1493,Z1493⟩,⟨(R u100 Z2685 100),(R Z6879 u110 110),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3561,(R Z7765 u110 110),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R (R Z5210 u20 20) u84 84),Z864,Z864⟩,⟨(R u100 Z1867 100),Z6338,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2958 113),Z7106,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z244,(R Z4112 u76 76),Z244,Z244⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5521,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2182 106),(R Z6543 u40 40),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3200,(R Z7275 u40 40),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z447 65),Z4458,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,Z6027,Z1356,Z1356⟩,⟨(R u113 Z2535 113),Z6707,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,Z7650,Z3359,Z3359⟩⟩,⟨⟨Z681,(R Z4920 u76 76),Z681,Z681⟩,⟨(R Z1521 u22 22),Z6170,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2744 113),Z6914,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3613,(R (R Z7819 u40 40) u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z962,(R (R (R Z5233 u20 20) u84 84) u124 124),Z962,Z962⟩,⟨(R u38 Z1930 38),(R Z6434 u110 110),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u106 Z3010 106),(R Z7127 u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4186,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1280,Z5660,Z1280,Z1280⟩,⟨(R Z2342 u110 110),Z6572,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3241 63),Z7360,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4640,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1390,(R Z6060 u94 94),Z1390,Z1390⟩,⟨(R u113 Z2569 113),Z6736,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3458,Z7687,Z3458,Z3458⟩⟩,⟨⟨(R Z719 u110 110),(R Z4967 u76 76),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1627 u24 24),Z6204,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2811 63),Z6974,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3922,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1057 86),(R (R Z5263 u20 20) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2006,(R Z6466 u40 40),Z2006,Z2006⟩,⟨(R Z3094 u44 44),Z7176,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4222 u20 20) u84 84),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1298,Z5879,Z1298,Z1298⟩,⟨Z2401,Z6620,Z2401,Z2401⟩,⟨(R u127 Z3261 127),Z7577,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4720 u112 112),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6092,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2622 113),(R Z6825 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3505,(R (R Z7728 u94 94) u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5059 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6236,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2870,Z6998,Z2870,Z2870⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),Z5140,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6292,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u49 Z2920 49),(R Z7046 u40 40),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4056 u20 20) u76 76) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5312 u20 20) u84 84) u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2107 u42 42),(R Z6522 u94 94),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3177,Z7249,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z408 1),Z4340,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,(R Z6003 u40 40),Z1330,Z1330⟩,⟨(R u49 Z2518 49),(R Z6690 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,Z7632,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z648 79),(R Z4820 u107 107),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1497 u94 94),Z6140,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2706 49),Z6886,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3577,(R Z7772 u110 110),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3832,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z888 u20 20),(R (R Z5217 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1885,Z6402,Z1885,Z1885⟩,⟨Z2976,(R Z7114 u110 110),Z2976,Z2976⟩⟩,⟨⟨(R u38 Z262 38),Z4132,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1235,Z5539,Z1235,Z1235⟩,⟨(R Z2211 u44 44),Z6548,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3214,(R Z7289 u110 110),Z3214,Z3214⟩⟩,⟨⟨Z455,Z4496,Z455,Z455⟩,⟨Z1366,Z6034,Z1366,Z1366⟩,⟨(R u113 Z2540 113),Z6713,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,Z7658,Z3395,Z3395⟩⟩,⟨⟨Z688,(R (R (R Z4925 u20 20) u76 76) u84 84),Z688,Z688⟩,⟨Z1553,Z6184,Z1553,Z1553⟩,⟨Z2764,(R Z6925 u40 40),Z2764,Z2764⟩,⟨Z3617,(R (R Z7829 u40 40) u110 110),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R (R Z5242 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1934 38),Z6444,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z3024 63),Z7135,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4195 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1286,Z5731,Z1286,Z1286⟩,⟨Z2347,(R Z6587 u110 110),Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R Z7381 u40 40),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4678 u107 107) u112 112),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1395,Z6068,Z1395,Z1395⟩,⟨(R u113 Z2573 113),(R Z6744 u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3465,(R (R Z7693 u94 94) u110 110),Z3465,Z3465⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R (R Z4977 u76 76) u124 124),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨(R Z1631 u24 24),Z6211,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2829,Z6980,Z2829,Z2829⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3978,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z5267 u20 20) u84 84),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2016,(R Z6478 u110 110),Z2016,Z2016⟩,⟨Z3124,Z7215,Z3124,Z3124⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4234 u20 20) u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1302,Z5918,Z1302,Z1302⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6626,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7586 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z577,(R Z4737 u76 76),Z577,Z577⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z6098,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2633 113),(R (R Z6835 u94 94) u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3522,(R Z7741 u40 40),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5067 u20 20) u84 84) u107 107),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z6248,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7009 u40 40),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3797,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5179 u107 107) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1857 100),Z6310,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2930 49),Z7070,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4078 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1159 88),Z5456,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2135 u107 107),(R Z6530 u94 94),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3188,Z7255,Z3188,Z3188⟩⟩,⟨⟨(R u1 Z420 1),(R Z4364 u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1337 u94 94),(R Z6014 u110 110),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2527 113),(R Z6696 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R Z7641 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z659 79),(R Z4855 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1504,(R Z6154 u110 110),Z1504,Z1504⟩,⟨(R u49 Z2719 49),(R Z6894 u40 40),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3589,(R Z7781 u40 40),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3848,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z914 u84 84),(R (R Z5221 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1913,Z6410,Z1913,Z1913⟩,⟨(R Z2989 u42 42),(R Z7118 u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u86 Z285 86),Z4146,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1259,(R Z5577 u112 112),Z1259,Z1259⟩,⟨Z2300,Z6558,Z2300,Z2300⟩,⟨(R (R Z3227 u94 94) u110 110),(R Z7300 u40 40),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨Z470,(R Z4508 u124 124),Z470,Z470⟩,⟨Z1375,Z6040,Z1375,Z1375⟩,⟨(R u49 Z2545 49),Z6722,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3415,(R (R Z7669 u40 40) u110 110),Z3415,Z3415⟩⟩,⟨⟨Z692,(R (R (R Z4932 u20 20) u76 76) u84 84),Z692,Z692⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6192 u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u86 Z2783 86),Z6959,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3632,(R Z7838 u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1038,(R (R Z5247 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u38 Z1944 38),(R Z6450 u94 94),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z3057 127),Z7150,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4200 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1290,Z5751,Z1290,Z1290⟩,⟨(R u38 Z2356 38),Z6596,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3252 127),(R Z7446 u40 40),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4696 u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1401,(R Z6076 u40 40),Z1401,Z1401⟩,⟨Z2593,(R Z6757 u40 40),Z2593,Z2593⟩,⟨Z3491,(R (R Z7705 u40 40) u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z731 15),(R Z4991 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1659,(R Z6220 u110 110),Z1659,Z1659⟩,⟨(R u127 Z2846 127),(R Z6986 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3688⟩⟩,⟨⟨⟨Z146,Z3992,Z146,Z146⟩,⟨(R u86 Z1109 86),(R (R (R Z5300 u20 20) u84 84) u107 107),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2027,(R Z6494 u94 94),Z2027,Z2027⟩,⟨(R u63 Z3138 63),Z7226,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4242 u20 20) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1306,Z5962,Z1306,Z1306⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6640 u40 40) u110 110),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3270 63),Z7595,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4751 u20 20) u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1455,Z6106,Z1455,Z1455⟩,⟨Z2645,(R Z6841 u40 40),Z2645,Z2645⟩,⟨Z3539,(R Z7748 u40 40),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5071 u20 20) u84 84) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1788 u36 36),Z6256,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u88 Z2889 88),(R Z7019 u40 40),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),Z5110,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1845 100),Z6272,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u88 Z2900 88),(R Z7033 u110 110),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u100 Z174 100),Z4038,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u86 Z1121 86),(R (R (R Z5305 u20 20) u84 84) u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z6507 u40 40) u94 94),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 Z3154 127),Z7235,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z394,(R (R (R Z4248 u20 20) u84 84) u124 124),Z394,Z394⟩,⟨Z1317,(R Z5988 u94 94),Z1317,Z1317⟩,⟨(R u49 Z2510 49),(R Z6648 u40 40),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3292 127),(R (R Z7614 u40 40) u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4773 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1490,(R Z6125 u94 94),Z1490,Z1490⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6859 u110 110),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3557,(R Z7755 u110 110),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3820,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5192 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6328,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u113 Z2947 113),(R Z7100 u40 40),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4104 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5510,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6539,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3197,Z7270,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z437 65),Z4410,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1349,Z6022,Z1349,Z1349⟩,⟨(R u113 Z2532 113),Z6703,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,Z7646,Z3352,Z3352⟩⟩,⟨⟨Z677,(R Z4909 u76 76),Z677,Z677⟩,⟨Z1513,Z6163,Z1513,Z1513⟩,⟨(R u113 Z2738 113),Z6909,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3598,(R Z7802 u40 40),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z941 u20 20),(R (R Z5230 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1922 u102 102),Z6418,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u106 Z3001 106),(R (R Z7124 u94 94) u110 110),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4176 u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1267,(R Z5606 u124 124),Z1267,Z1267⟩,⟨Z2338,Z6564,Z2338,Z2338⟩,⟨(R u63 Z3234 63),(R (R Z7346 u40 40) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4550,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1387,Z6054,Z1387,Z1387⟩,⟨(R u49 Z2550 49),Z6729,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3437,(R Z7683 u110 110),Z3437,Z3437⟩⟩,⟨⟨Z702,(R Z4958 u76 76),Z702,Z702⟩,⟨Z1606,Z6199,Z1606,Z1606⟩,⟨(R Z2800 u102 102),Z6970,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1051 86),(R (R Z5257 u20 20) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1990,Z6458,Z1990,Z1990⟩,⟨Z3082,(R Z7168 u110 110),Z3082,Z3082⟩⟩,⟨⟨Z353,(R (R Z4210 u20 20) u84 84),Z353,Z353⟩,⟨Z1295,(R (R Z5869 u112 112) u124 124),Z1295,Z1295⟩,⟨Z2364,(R Z6615 u110 110),Z2364,Z2364⟩,⟨(R u127 Z3257 127),(R Z7484 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4712 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1413,(R Z6087 u110 110),Z1413,Z1413⟩,⟨(R u49 Z2598 49),Z6816,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,(R (R Z7715 u40 40) u94 94),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z743 79),(R Z5011 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6230,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2855,(R Z6994 u40 40),Z2855,Z2855⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3765,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R Z5134 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1850 100),Z6286,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u88 Z2905 88),Z7041,(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨(R u1 Z199 1),(R (R (R Z4053 u20 20) u76 76) u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1142,(R (R (R Z5309 u20 20) u84 84) u112 112),Z1142,Z1142⟩,⟨Z2099,(R (R Z6518 u94 94) u110 110),Z2099,Z2099⟩,⟨(R u127 Z3165 127),(R (R Z7241 u40 40) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u88 Z399 88),(R (R Z4252 u20 20) u84 84),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1324,Z5996,Z1324,Z1324⟩,⟨(R u49 Z2515 49),(R Z6660 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R Z7628 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4782 u20 20) u84 84) u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1494 u94 94),Z6132,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6880 u110 110),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3566,Z7766,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z5211 u20 20) u84 84),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1871,Z6342,Z1871,Z1871⟩,⟨Z2961,(R Z7107 u94 94),Z2961,Z2961⟩⟩,⟨⟨Z247,(R (R Z4116 u76 76) u124 124),Z247,Z247⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5528 u112 112),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6544 u40 40),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3201,(R Z7276 u40 40),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z449 65),Z4470,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1357,Z6030,Z1357,Z1357⟩,⟨(R u113 Z2536 113),Z6710,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,Z7651,Z3375,Z3375⟩⟩,⟨⟨Z683,(R (R (R Z4922 u20 20) u76 76) u84 84),Z683,Z683⟩,⟨(R Z1522 u22 22),Z6172,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2745 113),Z6915,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3614,(R Z7821 u40 40),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z963,(R (R Z5234 u20 20) u84 84),Z963,Z963⟩,⟨(R u38 Z1931 38),(R Z6436 u110 110),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u106 Z3011 106),Z7129,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z315 15),Z4188,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1282,Z5701,Z1282,Z1282⟩,⟨(R Z2343 u110 110),(R Z6575 u40 40),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3243 63),(R Z7363 u40 40),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4648,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1392,Z6062,Z1392,Z1392⟩,⟨(R u113 Z2570 113),(R Z6737 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,(R Z7689 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R Z4968 u76 76),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R Z1628 u24 24),(R Z6207 u40 40),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2814 63),(R Z6975 u40 40),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3950 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1058 86),(R (R (R Z5264 u20 20) u84 84) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2007,(R Z6467 u40 40),Z2007,Z2007⟩,⟨(R Z3095 u44 44),(R Z7181 u40 40),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4230 u20 20) u84 84) u107 107),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1299,Z5890,Z1299,Z1299⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6622,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7578 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z567,(R Z4722 u124 124),Z567,Z567⟩,⟨(R (R Z1442 u84 84) u124 124),Z6094,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u113 Z2623 113),Z6827,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,(R (R Z7729 u94 94) u110 110),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5061 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,Z6242,Z1712,Z1712⟩,⟨(R Z2880 u40 40),Z6999,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z787 79),(R Z5144 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1854 100),Z6298,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2921 49),(R Z7049 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4064 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1154 u24 24),Z5420,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2108 u42 42),(R Z6526 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3182,(R Z7250 u40 40),Z3182,Z3182⟩⟩,⟨⟨(R u1 Z411 1),(R Z4348 u107 107),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1334,(R Z6004 u40 40),Z1334,Z1334⟩,⟨(R u49 Z2524 49),(R Z6691 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,(R Z7633 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z656 79),(R Z4822 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1499,(R Z6142 u40 40),Z1499,Z1499⟩,⟨(R u49 Z2707 49),Z6888,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3578,(R (R Z7778 u40 40) u110 110),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3842,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z889 u22 22),(R (R (R Z5218 u20 20) u84 84) u112 112),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1887,Z6404,Z1887,Z1887⟩,⟨Z2978,Z7115,Z2978,Z2978⟩⟩,⟨⟨(R Z268 u22 22),Z4140,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1236,(R Z5540 u124 124),Z1236,Z1236⟩,⟨(R Z2212 u44 44),(R Z6554 u110 110),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3224 u110 110),Z7290,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z459,(R Z4498 u112 112),Z459,Z459⟩,⟨Z1369,Z6035,Z1369,Z1369⟩,⟨(R u49 Z2542 49),Z6716,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,(R Z7660 u40 40),Z3397,Z3397⟩⟩,⟨⟨Z689,(R (R (R Z4926 u20 20) u76 76) u84 84),Z689,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6186,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u38 Z2767 38),Z6934,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3618,(R Z7830 u40 40),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,⟨(R Z967 u84 84),(R (R (R Z5243 u20 20) u84 84) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1941 38),Z6445,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z3025 63),Z7136,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4196 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1287,(R Z5738 u107 107),Z1287,Z1287⟩,⟨(R u38 Z2350 38),(R Z6588 u110 110),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3249 127),Z7422,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4680 u107 107) u112 112),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1397,Z6070,Z1397,Z1397⟩,⟨(R u113 Z2574 113),Z6746,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3467,(R Z7695 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z727 15),(R Z4978 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u88 Z1649 88),Z6212,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 Z2834 127),Z6981,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3980,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R (R Z5288 u20 20) u84 84) u112 112),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2019,Z6482,Z2019,Z2019⟩,⟨(R u63 Z3127 63),(R Z7216 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z380,(R (R Z4236 u20 20) u84 84),Z380,Z380⟩,⟨Z1303,Z5956,Z1303,Z1303⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6631 u40 40),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7587 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z579,(R Z4740 u76 76),Z579,Z579⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z6099,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2634 113),(R Z6837 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,(R Z7744 u110 110),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5068 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,(R Z6250 u94 94),Z1765,Z1765⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7012 u110 110),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5182 u107 107),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6311,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u49 Z2932 49),(R Z7078 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4080 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1161 88),Z5463,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6534,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3190,Z7256,Z3190,Z3190⟩⟩,⟨⟨(R u1 Z423 1),Z4374,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1339 u94 94),(R Z6015 u110 110),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2528 113),(R Z6698 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,(R Z7642 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z660 79),(R Z4857 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1506,(R Z6155 u110 110),Z1506,Z1506⟩,⟨(R u113 Z2727 113),Z6899,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3591,(R Z7792 u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3849,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,(R (R Z5222 u20 20) u84 84),Z917,Z917⟩,⟨Z1917,Z6411,Z1917,Z1917⟩,⟨(R Z2990 u42 42),(R Z7119 u94 94),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u86 Z287 86),Z4160,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1260,Z5580,Z1260,Z1260⟩,⟨Z2302,Z6559,Z2302,Z2302⟩,⟨(R (R Z3228 u94 94) u110 110),(R Z7321 u94 94),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨Z471,Z4510,Z471,Z471⟩,⟨Z1376,Z6042,Z1376,Z1376⟩,⟨(R u49 Z2546 49),Z6723,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,(R Z7670 u40 40),Z3417,Z3417⟩⟩,⟨⟨Z693,(R (R (R (R Z4933 u20 20) u76 76) u84 84) u112 112),Z693,Z693⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6194,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u86 Z2788 86),(R Z6960 u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3633,Z7840,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1044 u22 22),(R (R (R Z5252 u20 20) u84 84) u107 107),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z6452 u94 94),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u127 Z3062 127),(R (R Z7154 u40 40) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4202 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1291,(R Z5752 u124 124),Z1291,Z1291⟩,⟨(R u38 Z2357 38),Z6598,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3253 127),(R Z7449 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4700,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1404,Z6078,Z1404,Z1404⟩,⟨Z2594,(R Z6760 u110 110),Z2594,Z2594⟩,⟨Z3493,(R (R Z7708 u94 94) u110 110),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z732 15),(R Z5001 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6222,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2847 127),(R (R Z6988 u94 94) u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3697⟩⟩,⟨⟨⟨Z152,Z4020,Z152,Z152⟩,⟨(R u86 Z1112 86),(R (R (R (R Z5301 u20 20) u84 84) u107 107) u124 124),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2028,(R Z6495 u94 94),Z2028,Z2028⟩,⟨(R u63 Z3140 63),(R Z7227 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4244 u20 20) u84 84),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1307,Z5964,Z1307,Z1307⟩,⟨(R Z2477 u44 44),(R Z6642 u40 40),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3271 63),Z7596,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4769 u20 20) u84 84),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1464,Z6108,Z1464,Z1464⟩,⟨Z2647,Z6842,Z2647,Z2647⟩,⟨Z3540,(R (R Z7750 u40 40) u110 110),Z3540,Z3540⟩⟩,⟨⟨Z758,(R (R Z5072 u20 20) u84 84),Z758,Z758⟩,⟨(R Z1789 u36 36),Z6260,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u88 Z2892 88),(R Z7020 u40 40),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R Z5111 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z6278 u110 110),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u88 Z2901 88),Z7034,(R u88 Z2901 88),(R u88 Z2901 88)⟩⟩,⟨⟨(R u100 Z180 100),Z4040,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R Z5306 u20 20) u84 84),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2083,(R Z6510 u94 94),Z2083,Z2083⟩,⟨(R u127 Z3162 127),Z7236,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 Z395 88),(R (R Z4249 u20 20) u84 84),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1318,Z5990,Z1318,Z1318⟩,⟨(R u49 Z2511 49),(R Z6651 u40 40),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3294 127),(R Z7616 u40 40),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4779 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1491,(R Z6126 u94 94),Z1491,Z1491⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z6865 u40 40) u110 110),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3559,(R Z7763 u110 110),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5208 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1863 100),(R Z6334 u110 110),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2953 113),(R Z7103 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4108 u76 76) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5519 u124 124),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6540,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3198,(R Z7272 u40 40),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z440 65),Z4426,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,Z6023,Z1350,Z1350⟩,⟨(R u113 Z2533 113),Z6704,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3355,(R Z7648 u110 110),Z3355,Z3355⟩⟩,⟨⟨Z678,(R Z4910 u76 76),Z678,Z678⟩,⟨Z1516,Z6164,Z1516,Z1516⟩,⟨(R u113 Z2739 113),(R Z6910 u40 40),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3601,(R Z7812 u110 110),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z960,(R (R (R Z5231 u20 20) u84 84) u112 112),Z960,Z960⟩,⟨Z1923,Z6426,Z1923,Z1923⟩,⟨(R u106 Z3008 106),(R Z7125 u94 94),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z305 15),Z4178,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1268,Z5655,Z1268,Z1268⟩,⟨Z2339,Z6566,Z2339,Z2339⟩,⟨(R u63 Z3237 63),Z7354,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4628 u107 107),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1388,Z6056,Z1388,Z1388⟩,⟨(R u49 Z2551 49),Z6730,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3452,(R Z7684 u110 110),Z3452,Z3452⟩⟩,⟨⟨Z708,(R (R Z4962 u76 76) u112 112),Z708,Z708⟩,⟨Z1618,Z6200,Z1618,Z1618⟩,⟨Z2806,(R Z6971 u94 94),Z2806,Z2806⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3906 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1052 86),(R (R Z5260 u20 20) u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2001 u40 40),Z6460,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3086,(R Z7169 u110 110),Z3086,Z3086⟩⟩,⟨⟨Z354,(R (R Z4211 u20 20) u84 84),Z354,Z354⟩,⟨Z1296,(R Z5870 u112 112),Z1296,Z1296⟩,⟨(R u38 Z2368 38),(R Z6616 u110 110),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3258 127),(R Z7567 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4714 u112 112) u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1416 u20 20),(R Z6088 u110 110),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u49 Z2610 49),Z6817,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3501,(R (R Z7716 u40 40) u94 94),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5032 u76 76) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6231,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2859,Z6995,Z2859,Z2859⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3767,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u15 Z767 15),Z5135,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1851 100),Z6288,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2906,(R Z7042 u94 94),Z2906,Z2906⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1148,(R (R (R Z5310 u20 20) u84 84) u124 124),Z1148,Z1148⟩,⟨(R Z2104 u42 42),(R (R Z6519 u94 94) u110 110),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3166 127),(R (R Z7244 u94 94) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z401,Z4320,Z401,Z401⟩,⟨Z1328,Z6000,Z1328,Z1328⟩,⟨(R u49 Z2516 49),Z6668,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3318,(R Z7629 u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4783 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1495 u94 94),Z6136,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2700,Z6881,Z2700,Z2700⟩,⟨Z3572,Z7767,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z5214 u20 20) u84 84),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u38 Z1873 38),Z6344,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2965,Z7108,Z2965,Z2965⟩⟩,⟨⟨Z249,(R (R Z4122 u20 20) u84 84),Z249,Z249⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5531,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2203,Z6546,Z2203,Z2203⟩,⟨Z3203,(R Z7277 u40 40),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z450 65),Z4484,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1363,Z6031,Z1363,Z1363⟩,⟨(R u113 Z2537 113),Z6711,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,(R Z7653 u40 40),Z3378,Z3378⟩⟩,⟨⟨Z684,(R (R (R Z4923 u20 20) u76 76) u84 84),Z684,Z684⟩,⟨(R Z1525 u22 22),Z6174,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2750,(R Z6921 u94 94),Z2750,Z2750⟩,⟨Z3615,(R (R Z7827 u40 40) u110 110),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z964 u84 84),(R (R Z5235 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1932 38),Z6438,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z3013 u124 124),(R Z7130 u40 40),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4193 u20 20) u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1283,(R Z5704 u112 112),Z1283,Z1283⟩,⟨(R Z2344 u110 110),(R Z6576 u40 40),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3245 63),(R Z7377 u40 40),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z502,(R Z4674 u107 107),Z502,Z502⟩,⟨Z1393,Z6063,Z1393,Z1393⟩,⟨(R u113 Z2571 113),Z6738,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3463,(R (R Z7690 u40 40) u94 94),Z3463,Z3463⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R (R Z4975 u76 76) u112 112),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z1629,(R Z6208 u40 40),Z1629,Z1629⟩,⟨(R u63 Z2815 63),Z6976,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3966 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1059 86),(R (R Z5265 u20 20) u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2010,Z6470,Z2010,Z2010⟩,⟨(R Z3096 u44 44),Z7190,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4231 u20 20) u84 84) u107 107),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1300,Z5907,Z1300,Z1300⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6623,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,(R (R Z7581 u40 40) u94 94),Z3264,Z3264⟩⟩,⟨⟨Z568,(R Z4724 u124 124),Z568,Z568⟩,⟨(R (R Z1443 u76 76) u124 124),Z6095,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u113 Z2624 113),(R Z6829 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3519,(R Z7734 u40 40),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5062 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6244,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2881 u24 24),Z7000,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z792 79),Z5145,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6302,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u49 Z2926 49),Z7052,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4068 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1156 88),(R Z5427 u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2115 106),(R Z6527 u94 94),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3184,(R Z7253 u110 110),Z3184,Z3184⟩⟩,⟨⟨(R u1 Z414 1),(R Z4356 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1335 u94 94),Z6007,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u113 Z2525 113),(R Z6692 u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R (R Z7636 u40 40) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z657 79),(R Z4845 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1501,(R Z6144 u40 40),Z1501,Z1501⟩,⟨(R u49 Z2713 49),Z6889,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3579,(R Z7779 u40 40),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3843,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z907 86),(R (R Z5219 u20 20) u84 84),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z1911,(R Z6406 u94 94),Z1911,Z1911⟩,⟨Z2987,Z7116,Z2987,Z2987⟩⟩,⟨⟨(R u86 Z276 86),Z4142,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1256,Z5541,Z1256,Z1256⟩,⟨(R Z2214 u44 44),(R Z6555 u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3225 u94 94),Z7291,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z460,Z4502,Z460,Z460⟩,⟨Z1370,Z6036,Z1370,Z1370⟩,⟨(R u49 Z2543 49),(R Z6720 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3399,(R Z7663 u110 110),Z3399,Z3399⟩⟩,⟨⟨Z690,(R (R (R Z4929 u20 20) u76 76) u84 84),Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6188,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2775 u22 22),Z6936,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3619,(R Z7832 u40 40),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨Z969,(R (R Z5244 u20 20) u84 84),Z969,Z969⟩,⟨(R u38 Z1942 38),Z6446,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z3031 63),(R Z7138 u40 40),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4197 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1288,(R Z5747 u112 112),Z1288,Z1288⟩,⟨Z2351,Z6590,Z2351,Z2351⟩,⟨(R u127 Z3250 127),(R Z7427 u40 40),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4684 u107 107),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1398,Z6072,Z1398,Z1398⟩,⟨(R u113 Z2576 113),Z6752,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3488,(R Z7696 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z728 15),(R Z4980 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u88 Z1650 88),(R Z6218 u110 110),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 Z2837 127),(R Z6982 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3684⟩⟩,⟨⟨⟨Z139,(R (R Z3982 u20 20) u84 84),Z139,Z139⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z5290 u20 20) u84 84) u124 124),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2024,Z6486,Z2024,Z2024⟩,⟨(R u63 Z3128 63),(R Z7220 u40 40),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4238 u20 20) u84 84) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1304,Z5958,Z1304,Z1304⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6632 u40 40),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),(R Z7590 u40 40),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z586,(R (R Z4747 u76 76) u112 112),Z586,Z586⟩,⟨Z1447,Z6100,Z1447,Z1447⟩,⟨(R u113 Z2635 113),(R Z6838 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3525,Z7745,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5069 u20 20) u84 84) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1786 u36 36),(R Z6252 u94 94),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7014,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5186,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6312,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2940 113),Z7080,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4092 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1162 88),(R Z5484 u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6535,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3194,(R Z7258 u40 40),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z424 1),Z4380,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1340 u94 94),(R Z6016 u110 110),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u113 Z2529 113),(R Z6699 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3335,Z7643,Z3335,Z3335⟩⟩,⟨⟨Z669,(R (R Z4890 u107 107) u112 112),Z669,Z669⟩,⟨Z1507,(R Z6156 u110 110),Z1507,Z1507⟩,⟨(R u113 Z2731 113),Z6905,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3593,(R Z7793 u110 110),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z934,(R (R Z5223 u20 20) u84 84),Z934,Z934⟩,⟨(R Z1918 u102 102),Z6412,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2991 u42 42),(R Z7120 u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4168 u107 107),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1262,(R Z5581 u112 112),Z1262,Z1262⟩,⟨Z2312,Z6560,Z2312,Z2312⟩,⟨(R (R Z3229 u94 94) u110 110),Z7331,(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨Z480,(R Z4538 u112 112),Z480,Z480⟩,⟨Z1377,Z6044,Z1377,Z1377⟩,⟨(R u49 Z2547 49),(R Z6724 u40 40),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R Z7671 u40 40),Z3418,Z3418⟩⟩,⟨⟨Z694,(R (R (R Z4934 u20 20) u76 76) u84 84),Z694,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6195,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u86 Z2792 86),Z6961,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3635,Z7842,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1045 u22 22),(R (R (R Z5254 u20 20) u84 84) u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6454,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z7156 u40 40),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4206 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1292,(R (R Z5824 u107 107) u112 112),Z1292,Z1292⟩,⟨Z2358,Z6599,Z2358,Z2358⟩,⟨(R u127 Z3254 127),Z7451,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4704 u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1406,Z6079,Z1406,Z1406⟩,⟨(R u49 Z2595 49),Z6791,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3495,(R Z7710 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z735 15),(R Z5007 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6226,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2849 127),(R Z6990 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3699⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4028 u107 107),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R (R Z5302 u20 20) u84 84) u107 107),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2029,(R Z6496 u94 94),Z2029,Z2029⟩,⟨(R u127 Z3151 127),Z7228,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4245 u20 20) u84 84) u124 124),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1308,Z5968,Z1308,Z1308⟩,⟨(R Z2478 u40 40),(R Z6643 u40 40),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3272 63),(R Z7598 u40 40),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4770 u20 20) u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1465,Z6110,Z1465,Z1465⟩,⟨Z2652,(R Z6844 u110 110),Z2652,Z2652⟩,⟨Z3542,(R Z7751 u40 40),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z759 15),Z5102,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1797 100),Z6264,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u88 Z2895 88),(R Z7021 u40 40),(R u88 Z2895 88),(R u88 Z2895 88)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),Z5114,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1848 100),(R Z6280 u110 110),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u88 Z2903 88),Z7036,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4044 u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1129,(R (R (R Z5307 u20 20) u84 84) u112 112),Z1129,Z1129⟩,⟨Z2095,(R Z6512 u94 94),Z2095,Z2095⟩,⟨(R u127 Z3163 127),Z7237,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4250 u20 20) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1322,Z5991,Z1322,Z1322⟩,⟨(R u49 Z2512 49),(R Z6652 u40 40),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3299 127),(R Z7617 u40 40),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4780 u20 20) u84 84) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1492,Z6130,Z1492,Z1492⟩,⟨(R u100 Z2679 100),(R Z6867 u40 40),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3560,(R Z7764 u110 110),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5209 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6336 u110 110),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2956 113),Z7105,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4110 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1218 88),Z5520,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6542 u40 40),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3199,(R (R Z7274 u40 40) u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z446 65),(R Z4454 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z6026,Z1355,Z1355⟩,⟨(R u113 Z2534 113),Z6706,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,Z7649,Z3357,Z3357⟩⟩,⟨⟨Z679,(R (R Z4917 u76 76) u112 112),Z679,Z679⟩,⟨Z1519,Z6166,Z1519,Z1519⟩,⟨(R u113 Z2743 113),(R Z6913 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3602,(R Z7813 u110 110),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z961,(R (R Z5232 u20 20) u84 84),Z961,Z961⟩,⟨(R u38 Z1929 38),Z6428,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z3009,(R Z7126 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z308 15),(R Z4184 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1274,(R Z5659 u112 112),Z1274,Z1274⟩,⟨Z2341,Z6567,Z2341,Z2341⟩,⟨(R u63 Z3238 63),(R Z7358 u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z491,(R Z4636 u112 112),Z491,Z491⟩,⟨Z1389,(R Z6058 u94 94),Z1389,Z1389⟩,⟨(R u113 Z2568 113),Z6731,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3456,Z7685,Z3456,Z3456⟩⟩,⟨⟨(R Z718 u94 94),(R Z4966 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1619,Z6202,Z1619,Z1619⟩,⟨(R u63 Z2808 63),Z6972,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3914,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1053 86),(R (R (R Z5262 u20 20) u84 84) u107 107),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2004,Z6462,Z2004,Z2004⟩,⟨(R Z3092 u44 44),Z7172,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z364,(R (R Z4212 u20 20) u84 84),Z364,Z364⟩,⟨Z1297,(R (R Z5871 u112 112) u124 124),Z1297,Z1297⟩,⟨(R Z2371 u42 42),Z6618,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3260 127),(R Z7571 u40 40),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4716 u112 112) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1421,Z6090,Z1421,Z1421⟩,⟨(R u113 Z2621 113),Z6819,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3503,(R (R Z7717 u40 40) u94 94),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5058 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6234,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2860,(R Z6997 u110 110),Z2860,Z2860⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z768 15),Z5137,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6290,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2912,Z7043,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4055 u20 20) u76 76) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1150 u24 24),(R (R Z5311 u20 20) u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2105 u42 42),(R (R Z6520 u94 94) u110 110),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3175,(R Z7247 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z406,Z4324,Z406,Z406⟩,⟨Z1329,(R Z6002 u40 40),Z1329,Z1329⟩,⟨(R u49 Z2517 49),Z6670,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3319,Z7631,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z647 79),Z4815,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1496 u94 94),Z6138,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2701 49),Z6883,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3575,Z7768,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R (R Z5216 u20 20) u84 84) u107 107),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u38 Z1880 38),Z6346,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2966,(R Z7111 u40 40),Z2966,Z2966⟩⟩,⟨⟨Z258,(R (R Z4124 u20 20) u84 84),Z258,Z258⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5538 u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2204,Z6547,Z2204,Z2204⟩,⟨Z3208,(R Z7288 u110 110),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z452 65),(R Z4492 u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,Z6032,Z1364,Z1364⟩,⟨(R u113 Z2539 113),Z6712,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3392,(R Z7656 u110 110),Z3392,Z3392⟩⟩,⟨⟨Z685,(R (R (R Z4924 u20 20) u76 76) u84 84),Z685,Z685⟩,⟨(R Z1526 u22 22),Z6182,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2753,Z6922,Z2753,Z2753⟩,⟨Z3616,(R (R Z7828 u40 40) u110 110),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z965 u84 84),(R (R Z5236 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1933 38),Z6442,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z3018,(R Z7133 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4194 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1285,Z5706,Z1285,Z1285⟩,⟨(R Z2345 u110 110),Z6580,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3247 63),(R (R Z7379 u40 40) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4676 u107 107),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1394,Z6064,Z1394,Z1394⟩,⟨(R u113 Z2572 113),(R Z6741 u40 40),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3464,(R Z7691 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R Z4976 u76 76),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨(R Z1630 u24 24),Z6210,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2826 63),(R Z6978 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3976 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1075,(R (R (R Z5266 u20 20) u84 84) u124 124),Z1075,Z1075⟩,⟨Z2013,Z6472,Z2013,Z2013⟩,⟨(R Z3097 u44 44),(R Z7195 u40 40),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4232 u20 20) u84 84) u107 107),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1301,Z5915,Z1301,Z1301⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6624,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z7584 u94 94) u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z576,(R (R (R Z4734 u20 20) u76 76) u84 84),Z576,Z576⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z6096,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2632 113),(R (R Z6832 u40 40) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,Z7739,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5065 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 (R u100 Z1752 100) 106),Z6246,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7002 u40 40),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z5147,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u100 Z1856 100),(R Z6308 u94 94),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2927 49),(R Z7061 u40 40),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4076 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1158 88),Z5430,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2116 106),(R Z6528 u94 94),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3186,Z7254,Z3186,Z3186⟩⟩,⟨⟨(R u1 Z415 1),Z4360,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1336 u94 94),Z6008,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u113 Z2526 113),(R Z6695 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R (R Z7639 u94 94) u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z658 79),(R Z4853 u107 107),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1503,Z6146,Z1503,Z1503⟩,⟨(R u49 Z2718 49),(R Z6890 u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3585,(R Z7780 u40 40),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3847,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z908 86),(R (R (R Z5220 u20 20) u84 84) u124 124),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1912,(R Z6408 u94 94),Z1912,Z1912⟩,⟨(R Z2988 u42 42),Z7117,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u86 Z281 86),Z4144,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1257,(R Z5562 u112 112),Z1257,Z1257⟩,⟨Z2295,(R Z6556 u110 110),Z2295,Z2295⟩,⟨(R (R Z3226 u94 94) u110 110),Z7292,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨Z462,Z4504,Z462,Z462⟩,⟨Z1371,Z6038,Z1371,Z1371⟩,⟨(R u49 Z2544 49),Z6721,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3412,Z7665,Z3412,Z3412⟩⟩,⟨⟨Z691,(R (R (R (R Z4931 u20 20) u76 76) u84 84) u107 107),Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6190 u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2781,(R Z6942 u110 110),Z2781,Z2781⟩,⟨Z3620,(R Z7837 u110 110),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1023,(R (R (R Z5245 u20 20) u84 84) u124 124),Z1023,Z1023⟩,⟨(R u38 Z1943 38),Z6447,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z3037 63),(R Z7148 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4199 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1289,(R Z5749 u112 112),Z1289,Z1289⟩,⟨Z2352,Z6595,Z2352,Z2352⟩,⟨(R u127 Z3251 127),(R (R Z7437 u40 40) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z512,(R (R Z4688 u107 107) u124 124),Z512,Z512⟩,⟨Z1400,(R Z6075 u40 40),Z1400,Z1400⟩,⟨(R u113 Z2577 113),Z6754,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3489,(R (R Z7698 u40 40) u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4989 u76 76) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1655 u94 94),(R Z6219 u110 110),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u127 Z2840 127),(R (R Z6985 u40 40) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3686⟩⟩,⟨⟨⟨Z141,(R (R Z3984 u20 20) u84 84),Z141,Z141⟩,⟨(R u86 Z1108 86),(R (R (R (R Z5299 u20 20) u84 84) u107 107) u112 112),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2025,Z6490,Z2025,Z2025⟩,⟨(R u63 Z3136 63),(R Z7223 u110 110),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z383,(R (R (R Z4240 u20 20) u84 84) u112 112),Z383,Z383⟩,⟨Z1305,Z5959,Z1305,Z1305⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6639 u40 40) u110 110),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3269 63),(R Z7593 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4749 u76 76) u124 124),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1452,Z6102,Z1452,Z1452⟩,⟨(R u113 Z2636 113),Z6839,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,Z7746,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5070 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1787 u36 36),Z6254,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2886,(R (R Z7018 u40 40) u110 110),Z2886,Z2886⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5189 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1860 100),Z6316,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2943 113),Z7095,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4098 u76 76) u107 107),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1181,(R Z5486 u124 124),Z1181,Z1181⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6536,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3195,(R Z7265 u40 40),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z426 1),(R Z4406 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,Z6018,Z1341,Z1341⟩,⟨(R u113 Z2530 113),(R Z6700 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3341,Z7644,Z3341,Z3341⟩⟩,⟨⟨Z671,(R Z4900 u112 112),Z671,Z671⟩,⟨Z1510,Z6158,Z1510,Z1510⟩,⟨(R u113 Z2732 113),(R Z6906 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3595,(R (R Z7799 u40 40) u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z935,(R (R Z5224 u20 20) u84 84),Z935,Z935⟩,⟨(R Z1919 u102 102),Z6414,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u106 Z2997 106),(R (R Z7121 u40 40) u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z295 u102 102),Z4172,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1264,(R Z5583 u112 112),Z1264,Z1264⟩,⟨Z2318,Z6562,Z2318,Z2318⟩,⟨(R u63 Z3232 63),Z7333,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4542,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1381,Z6050,Z1381,Z1381⟩,⟨(R u49 Z2548 49),(R Z6727 u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,(R Z7672 u40 40),Z3420,Z3420⟩⟩,⟨⟨Z695,(R (R (R (R Z4935 u20 20) u76 76) u84 84) u124 124),Z695,Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6196,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u86 Z2794 86),(R Z6967 u110 110),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3637,(R Z7851 u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1046 u22 22),(R (R Z5255 u20 20) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1977,Z6455,Z1977,Z1977⟩,⟨Z3073,(R Z7157 u40 40),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4208 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1293,(R Z5828 u112 112),Z1293,Z1293⟩,⟨(R u38 Z2362 38),Z6600,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3255 127),(R (R Z7470 u40 40) u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4708,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1407,Z6080,Z1407,Z1407⟩,⟨(R u49 Z2596 49),Z6808,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3496,(R (R Z7712 u40 40) u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5008 u76 76) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6227,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2850 127),(R Z6991 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4034 u112 112),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R (R Z5303 u20 20) u84 84) u112 112),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u100 Z2062 100),(R Z6500 u94 94),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z3152 127),(R Z7231 u40 40),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z392,(R (R (R Z4246 u20 20) u84 84) u124 124),Z392,Z392⟩,⟨Z1312,Z5978,Z1312,Z1312⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6644 u40 40),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3273 63),Z7604,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4771 u20 20) u84 84),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1470,Z6118,Z1470,Z1470⟩,⟨Z2658,Z6846,Z2658,Z2658⟩,⟨Z3543,(R Z7752 u40 40),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z760 15),Z5103,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1798 100),(R Z6268 u40 40),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2897,Z7024,Z2897,Z2897⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26493 ok26493)
