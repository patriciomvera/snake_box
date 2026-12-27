import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s38081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105473) (lf 891787497707962376) (lf 57349)) (node (lf 221199) (lf 1116982328255512604) (lf 8117396146029278461990) (lf 221199)) (node (lf 68723570810909) (lf 8043591149838238384156) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925283) (lf 891817738975625228) (lf 1925283) (lf 1925283))) (node (node (lf 79791760533807327459983364) (lf 3244331) (lf 8707809033486695284744) (lf 79791760533807327459983364)) (node (lf 1035927981531652258) (lf 981891933633462330) (lf 8707755016679445807160) (lf 1035927981531652258)) (node (lf 7181393995) (lf 9150449850652492824628) (lf 7181393995) (lf 7181393995)) (node (lf 15906726059) (lf 111057050353700) (lf 15906726059) (lf 15906726059))) (node (node (lf 720655664502898824) (lf 3490145) (lf 9003074034455920082956) (lf 720655664502898824)) (node (lf 92487031301390908245950482) (lf 1117024662070427760) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396716473472877395984) (lf 1135012667535720512) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 68727597867109) (lf 882810542673657912) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10330428900450345598984) (lf 89619861930000) (lf 1098969576328445988) (lf 10330428900450345598984)) (node (lf 9076653868811560468630) (lf 8043708236831480463376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 122606687084582) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854497302812360888) (lf 1004423676739420234) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1335435) (lf 17249018081) (lf 8707610875103090622472) (lf 1335435)) (node (lf 1826967) (lf 981891932828155950) (lf 7748542329347709157414) (lf 1826967)) (node (lf 11806492703664705601568) (lf 9150449837458353291292) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443580645) (lf 1098983321835044876) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403029131) (lf 3424567) (lf 76969840771084) (lf 10403029131)) (node (lf 1333122668064718856) (lf 1080969474624847936) (lf 990902974870536252) (lf 1333122668064718856)) (node (lf 7315628107) (lf 9150666023434607001652) (lf 7315628107) (lf 7315628107)) (node (lf 16980484325) (lf 1004396186532397094) (lf 16980484325) (lf 16980484325))) (node (node (lf 29138736029715) (lf 3539313) (lf 8707610881700160389140) (lf 29138736029715)) (node (lf 31339638579221) (lf 6862891436130552741904) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832787653) (lf 1008919572671742024) (lf 14832787653) (lf 14832787653)) (node (lf 139104933028021) (lf 1099000916973879352) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3959660571) (lf 1135014318145765392) (lf 1062950674377408548) (lf 3959660571)) (node (lf 8120639541) (lf 9298239956233342550032) (lf 8120639541) (lf 8120639541)) (node (lf 8389402717) (lf 74773166325768) (lf 8389402717) (lf 8389402717)) (node (lf 68727732084845) (lf 1098993770618060882) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 10000343173) (lf 3375377) (lf 7305739390291907379208) (lf 10000343173)) (node (lf 10805813393) (lf 963869287243235380) (lf 8560172049193664806954) (lf 10805813393)) (node (lf 11953940559313576148996) (lf 8855446047466539712540) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 882786897200971796) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720901) (lf 3547567) (lf 9002758782482003574796) (lf 86321394720901)) (node (lf 15839084684) (lf 963883583041880142) (lf 8560199085085080240196) (lf 15839084684)) (node (lf 5302181903) (lf 8855364996966898057270) (lf 5302181903) (lf 5302181903)) (node (lf 8855513644349823500462) (lf 990896932522786854) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516071190661) (lf 3391869) (lf 990873288056471572) (lf 99516071190661)) (node (lf 64325524299797) (lf 7600869285471334072336) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426781003847) (lf 1117024657037197384) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130803) (lf 1004411581708681284) (lf 16712130803) (lf 16712130803))) (node (node (lf 1286173) (lf 963859940656201752) (lf 1044943972181000228) (lf 1286173)) (node (lf 864792845495992472) (lf 819738699897421848) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 794719) (lf 909832137216704520) (lf 794719) (lf 794719)) (node (lf 141304224719069) (lf 1099008066416705644) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11208302727) (lf 3522845) (lf 8560172030501967134728) (lf 11208302727)) (node (lf 1400995) (lf 981891933365026870) (lf 9003056040948131495986) (lf 1400995)) (node (lf 963883583311200390) (lf 8855446057362144362542) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803301) (lf 105014500835364) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13892722831) (lf 3293523) (lf 1098955282677465100) (lf 13892722831)) (node (lf 1433745) (lf 1135024766928781398) (lf 9003056051943247773766) (lf 1433745)) (node (lf 6510207049) (lf 1080966172667084858) (lf 6510207049) (lf 6510207049)) (node (lf 7852679219) (lf 1004423674591936554) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893319) (lf 113262784528419) (lf 8117513229723985657876) (lf 10268893319)) (node (lf 65424633258007) (lf 9297996761853464100880) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843353) (lf 8855446079352376918102) (lf 1843353) (lf 1843353)) (node (lf 13872528070710259417144) (lf 1098986069003329604) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 121506572230805) (lf 878301993364799516) (lf 7231889380094826070054) (lf 121506572230805)) (node (lf 138001260109979) (lf 1116976278525247512) (lf 138001260109979) (lf 138001260109979)) (node (lf 942183) (lf 666609717040283660) (lf 942183) (lf 942183)) (node (lf 909407) (lf 6567707497755597504520) (lf 909407) (lf 909407))))) (node (node (node (node (lf 155659) (lf 8658067521) (lf 1044909887320260616) (lf 155659)) (node (lf 778263) (lf 810743601377476654) (lf 909818389160493094) (lf 778263)) (node (lf 532543) (lf 819740898920677404) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 1004413776973873164) (lf 1876069) (lf 1876069))) (node (node (lf 684626317392527492) (lf 3359023) (lf 8707908112678497615880) (lf 684626317392527492)) (node (lf 3825524773) (lf 1080971125435793466) (lf 8560280143281303289912) (lf 3825524773)) (node (lf 1053962173398212802) (lf 981883680853655604) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250155) (lf 122609640030244) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570207763) (lf 3195235) (lf 81367887282196) (lf 5570207763)) (node (lf 133602945179827) (lf 1135043458626453624) (lf 133602945179827) (lf 133602945179827)) (node (lf 12470512453668972421186) (lf 8043744292016778559552) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250681396) (lf 1004411580903374904) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10268893321) (lf 927848735286345744) (lf 990885382684229668) (lf 10268893321)) (node (lf 31339772813337) (lf 9298086833846011674640) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675210) (lf 115461539487826) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 1062960575552520266) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 7158066364012550996100) (lf 17248821441) (lf 765686707470549000) (lf 7158066364012550996100)) (node (lf 1318945) (lf 1080971124630487086) (lf 8707809049979369701414) (lf 1318945)) (node (lf 1153027620231119008) (lf 981870486714122268) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443547845) (lf 122605478903828) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3391803) (lf 990868890009763852) (lf 13624270987)) (node (lf 10994520702000933650442) (lf 1135012670153392192) (lf 1044956066809086012) (lf 10994520702000933650442)) (node (lf 892997) (lf 864791188845625398) (lf 892997) (lf 892997)) (node (lf 7584210991) (lf 860288695038050342) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836929063844724740) (lf 3342709) (lf 8560090972305744085012) (lf 10182836929063844724740)) (node (lf 64325524299827) (lf 7895909104260166680592) (lf 64325524299827) (lf 64325524299827)) (node (lf 1810629) (lf 981902372551442504) (lf 1810629) (lf 1810629)) (node (lf 16980549861) (lf 122608834625596) (lf 16980549861) (lf 16980549861))) (node (node (lf 6107127819) (lf 878297595049787416) (lf 120952453562404) (lf 6107127819)) (node (lf 66524816023577) (lf 7084252369413516525592) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101305051) (lf 1004393985495842824) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366077) (lf 1044957723861254236) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221666949) (lf 3178773) (lf 8707691939896383438856) (lf 13221666949)) (node (lf 12953329817) (lf 1008913530995081268) (lf 8117396152626348228658) (lf 12953329817)) (node (lf 47834058006599) (lf 9298275991627431346204) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 1004413777510744084) (lf 15503777959) (lf 15503777959))) (node (node (lf 702640716170477700) (lf 3260741) (lf 7231952416195958210572) (lf 702640716170477700)) (node (lf 11142112669538808283150) (lf 1080977171206242382) (lf 8560280149878373056580) (lf 11142112669538808283150)) (node (lf 131405532717255) (lf 8855446061760190873654) (lf 131405532717255) (lf 131405532717255)) (node (lf 8657969261) (lf 1044926379995160614) (lf 8657969261) (lf 8657969261))) (node (node (lf 10537312389) (lf 3506557) (lf 7453367392674450538516) (lf 10537312389)) (node (lf 134702591025331) (lf 9150395787665754980368) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134471) (lf 8265105228598277226574) (lf 14430134471) (lf 14430134471)) (node (lf 16577880279) (lf 945863686705791044) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143888187405) (lf 1008913529116033048) (lf 990907372917112868) (lf 18143888187405)) (node (lf 1116998273120780440) (lf 9297978751853001097240) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1843423) (lf 990866690986729480) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975724) (lf 6789032397843495747592) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 11208417415) (lf 3522847) (lf 7748524298456525225992) (lf 11208417415)) (node (lf 3691372583) (lf 1080971125167358006) (lf 990893079265771576) (lf 3691372583)) (node (lf 4899528773) (lf 7084369478396991160372) (lf 4899528773) (lf 4899528773)) (node (lf 136355080093924) (lf 105015306240036) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 13892706439) (lf 3490135) (lf 8707745985290935238668) (lf 13892706439)) (node (lf 1974465) (lf 1080983770423492698) (lf 9003002010946742485066) (lf 1974465)) (node (lf 6510206993) (lf 8265123232001670463546) (lf 6510206993) (lf 6510206993)) (node (lf 16577896691) (lf 860288695843356722) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 734172510832263184) (lf 8707908119275567382548) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 8265006115321614434320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 9298239994716249522262) (lf 1794139) (lf 1794139)) (node (lf 16712130793) (lf 945864779774967878) (lf 16712130793) (lf 16712130793))) (node (node (lf 121506840682637) (lf 89620667236380) (lf 8707628905994274553894) (lf 121506840682637)) (node (lf 1126004372998078618) (lf 8043744270026546003992) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106994141370981130044981282) (lf 122604942032908) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105583) (lf 7305577260705321746440) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1204357) (lf 8657969249) (lf 6567788562548890320904) (lf 1204357)) (node (lf 1319055) (lf 878304193596047406) (lf 1098969576328626214) (lf 1319055)) (node (lf 1581247) (lf 8264979100320919928860) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 990868890211549196) (lf 7047258149) (lf 7047258149))) (node (node (lf 83572548509828) (lf 3522863) (lf 6124985642184786214924) (lf 83572548509828)) (node (lf 7046897703) (lf 1135014320964337722) (lf 9003074058645175894072) (lf 7046897703)) (node (lf 8634058124478159274122) (lf 1135006070465953844) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389533805) (lf 127550328922148) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403094675) (lf 3342691) (lf 1044916484390027284) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 7084234350616960499728) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698602707) (lf 8855446067257749012544) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028083) (lf 990896933730746424) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 101715094446217) (lf 981891930814890000) (lf 882803388063301668) (lf 101715094446217)) (node (lf 66524816023607) (lf 9150548910053085855760) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 860264503768612872) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 1098989367538212938) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 8560054936911655288840) (lf 2483101701)) (node (lf 6509830173) (lf 1135014320159031342) (lf 8707908129171172032550) (lf 6509830173)) (node (lf 614467) (lf 1134992876326420508) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 1004396185324437524) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 3277117) (lf 6272640659568023879692) (lf 1155085)) (node (lf 12550791339) (lf 119859854393416) (lf 1099005860212703292) (lf 12550791339)) (node (lf 892941) (lf 9298023804341949300790) (lf 892941) (lf 892941)) (node (lf 110620845065368920025317422) (lf 882810541465698342) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516071190675) (lf 3424633) (lf 8117396136133673811988) (lf 99516071190675)) (node (lf 33538930286629) (lf 9297861653864642740240) (lf 33538930286629) (lf 33538930286629)) (node (lf 1613973) (lf 1135024762163740744) (lf 1613973) (lf 1613973)) (node (lf 9298276040563618513076) (lf 120959097602108) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12550643867) (lf 878301993096364056) (lf 891820483057057828) (lf 12550643867)) (node (lf 136901614297269) (lf 9297861658262689251352) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853149) (lf 1004403881100640264) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419772) (lf 1098999268176199772) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2617319431) (lf 3375385) (lf 909801896486076424) (lf 2617319431)) (node (lf 15101075617) (lf 1135014320561684532) (lf 990889780730888242) (lf 15101075617)) (node (lf 98531217821735768226848834) (lf 864786790799114286) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121032807) (lf 1044940126843371540) (lf 8121032807) (lf 8121032807))) (node (node (lf 3154239499) (lf 3211591) (lf 8560117989505461846028) (lf 3154239499)) (node (lf 11745452175) (lf 981902377450422358) (lf 9003056050843736145988) (lf 11745452175)) (node (lf 999912930287337614) (lf 864793387868880954) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194345) (lf 1098983323579875366) (lf 16175194345) (lf 16175194345))) (node (node (lf 1237015) (lf 3408255) (lf 8707745989688981749780) (lf 1237015)) (node (lf 134152768102578) (lf 8264961079325340647440) (lf 134152768102578) (lf 134152768102578)) (node (lf 9076798001593970114710) (lf 9150593980134220103758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 1004423676336767044) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569869) (lf 1116999920173121560) (lf 1062970465587003428) (lf 51131384569869)) (node (lf 33539064487963) (lf 864774696171208728) (lf 33539064487963) (lf 33539064487963)) (node (lf 1843297) (lf 1044909887320743944) (lf 1843297) (lf 1843297)) (node (lf 1153060609204256988) (lf 7748263089678137262088) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1122313) (lf 3309861) (lf 9002902895471056437256) (lf 1122313)) (node (lf 30239724199943) (lf 1135014320695902262) (lf 7305793459875714990136) (lf 30239724199943)) (node (lf 4899528713) (lf 7084387492795500675124) (lf 4899528713) (lf 4899528713)) (node (lf 7449976939) (lf 14965768228) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140957193) (lf 3440987) (lf 8707773006888699510796) (lf 1140957193)) (node (lf 1466419) (lf 1080987063388209187) (lf 9003002015344788996178) (lf 1466419)) (node (lf 598033) (lf 9298239979323086733370) (lf 598033) (lf 598033)) (node (lf 16577880275) (lf 1004413779524010034) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 810737552788455440) (lf 801731996492808228) (lf 1253401)) (node (lf 101717107859607) (lf 927820693310603280) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626072694859) (lf 9150666047623862812768) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018101) (lf 1044943972181205062) (lf 17249018101) (lf 17249018101))) (node (node (lf 990879889489084564) (lf 963859940924637212) (lf 7231925408891845099558) (lf 990879889489084564)) (node (lf 35738222026781) (lf 9150593950447406153752) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 860285394758287372) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 8707529810309797806088) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1204359) (lf 17249050865) (lf 7305658325498614562824) (lf 1204359)) (node (lf 1269903) (lf 927848737299611694) (lf 8707745999584586399782) (lf 1269903)) (node (lf 1581121) (lf 864776895194464284) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 1044957718492545036) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 3309875) (lf 8559955859918876213260) (lf 2885804043)) (node (lf 7046733833) (lf 927848738507571264) (lf 1044942872669356092) (lf 7046733833)) (node (lf 614413) (lf 8855401024664405458996) (lf 614413) (lf 614413)) (node (lf 16175177963) (lf 134153237332004) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013756563) (lf 3211631) (lf 747678906030800916) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 8264825971336519286800) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810643) (lf 9298239982621621616704) (lf 1810643) (lf 1810643)) (node (lf 139104664576181) (lf 1062954527768805432) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416458905) (lf 1080971122617221136) (lf 882806686598234148) (lf 12416458905)) (node (lf 4362543157) (lf 8855446040869469945872) (lf 4362543157) (lf 4362543157)) (node (lf 53332555816989) (lf 860268901815189512) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 1044950569250971730) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483200005) (lf 3457287) (lf 8560090965708674318344) (lf 2483200005)) (node (lf 4362346513) (lf 878307492533633076) (lf 8117396148228301717546) (lf 4362346513)) (node (lf 1663171) (lf 8265105201110486532124) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 81368088805396) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887580933094851559428) (lf 3440961) (lf 7231871351402665394188) (lf 9887580933094851559428)) (node (lf 1400973) (lf 131954482479176) (lf 8560181070686570725444) (lf 1400973)) (node (lf 7315628045) (lf 1080963973643829302) (lf 7315628045) (lf 7315628045)) (node (lf 16175194287) (lf 909832139229970470) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925139) (lf 3539321) (lf 882786895388966932) (lf 12147925139)) (node (lf 64325255864357) (lf 9150368766067990708240) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443482261) (lf 1135026961187029064) (lf 16443482261) (lf 16443482261)) (node (lf 8121147447) (lf 134153237332028) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 878307490654584856) (lf 1062957271447273508) (lf 12550627467)) (node (lf 106115288703129) (lf 810731500642664472) (lf 106115288703129) (lf 106115288703129)) (node (lf 139103322218653) (lf 1004410478170505224) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245805) (lf 1062977070374420584) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4765048839) (lf 3375389) (lf 1098953083654209544) (lf 4765048839)) (node (lf 319523) (lf 107214598111286) (lf 7748515314347014651954) (lf 319523)) (node (lf 127008023109831) (lf 1080959575597318190) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121098345) (lf 1062972117538930708) (lf 8121098345) (lf 8121098345))) (node (node (lf 5301985295) (lf 3211601) (lf 909804095509331980) (lf 5301985295)) (node (lf 96218744414351) (lf 1080981569252753494) (lf 8560235114981610897478) (lf 96218744414351)) (node (lf 647241) (lf 9150449853951027707962) (lf 647241) (lf 647241)) (node (lf 17248952553) (lf 1004410480452206634) (lf 17248952553) (lf 17248952553))) (node (node (lf 5838675991) (lf 3539327) (lf 8117477200926966628372) (lf 5838675991)) (node (lf 134152768102548) (lf 837748700360425488) (lf 134152768102548) (lf 134152768102548)) (node (lf 16711950551) (lf 8265123247394833252438) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259515496) (lf 1062957277017636932) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 85837127663781805736280076) (lf 878297595318222876) (lf 1099008059235991588) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665754) (lf 9298023787849274884120) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564941984) (lf 1098983321566609416) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007735) (lf 9002641686692668473352) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1677860873) (lf 3424553) (lf 8707773004689676255240) (lf 1677860873)) (node (lf 100617059360903) (lf 107214866546746) (lf 8560172056890246201400) (lf 100617059360903)) (node (lf 57729259970569) (lf 9297996781644673400884) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 108864469516324) (lf 7181262891) (lf 7181262891))) (node (node (lf 88520417976457) (lf 3375457) (lf 8707854071681992327180) (lf 88520417976457)) (node (lf 32439284424723) (lf 1117015865977405536) (lf 9003056064037875679324) (lf 32439284424723)) (node (lf 7584096329) (lf 981890277923422272) (lf 7584096329) (lf 7584096329)) (node (lf 16309182643) (lf 1062954527366152242) (lf 16309182643) (lf 16309182643))) (node (node (lf 84626873552489231146975240) (lf 837759150552727568) (lf 909818389160312868) (lf 84626873552489231146975240)) (node (lf 7010591510958326464662) (lf 1080943082922901520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825607806998102042) (lf 105012756471820) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249018089) (lf 1098987168514957382) (lf 17249018089) (lf 17249018089))) (node (node (lf 270363) (lf 1008895937198424092) (lf 8707664934791293583398) (lf 270363)) (node (lf 68723570860061) (lf 6715425576528734748700) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 122604942229516) (lf 1892547) (lf 1892547)) (node (lf 2023615) (lf 801715503818375176) (lf 2023615) (lf 2023615)))))) (node (node (node (node (node (lf 90117) (lf 8658067577) (lf 909801896485879816) (lf 90117)) (node (lf 778267) (lf 1116999920441557020) (lf 8560118003799113007142) (lf 778267)) (node (lf 11658630518499585720348) (lf 8264952078723155656732) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1990851) (lf 891789698409218060) (lf 1990851) (lf 1990851))) (node (node (lf 84122371432583) (lf 3260715) (lf 8560280116893024223240) (lf 84122371432583)) (node (lf 1035923583015338118) (lf 1008908582051905594) (lf 9002902921859335503928) (lf 1035923583015338118)) (node (lf 6107521035) (lf 9298023803242437673012) (lf 6107521035) (lf 6107521035)) (node (lf 16040943819) (lf 122609103093796) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 3514795) (lf 747678904554389524) (lf 1204243)) (node (lf 92487031319405306755432466) (lf 1135039058432458864) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728595) (lf 8265069192104676802624) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 882806688410271800) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330428900450345582600) (lf 107212047974416) (lf 828755793682972708) (lf 10330428900450345582600)) (node (lf 1515577) (lf 8265069165716397735952) (lf 1515577) (lf 1515577)) (node (lf 138003407855819) (lf 105014501302310) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 1044946177043005514) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597579) (lf 17249018049) (lf 9002758780282980319240) (lf 1597579)) (node (lf 1564815) (lf 1008901984982138926) (lf 8117477210822571278374) (lf 1564815)) (node (lf 11806492703664705568800) (lf 9298023790048298139676) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638241477) (lf 1098955282677751820) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 3506487) (lf 882782497342259212) (lf 11476770955)) (node (lf 1400875) (lf 1080971125838446656) (lf 1062960569982206012) (lf 1400875)) (node (lf 6241738765) (lf 9298239976024551850036) (lf 6241738765) (lf 6241738765)) (node (lf 1135039063399416036) (lf 860285396503117862) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 29139004497941) (lf 3178869) (lf 765693304540315668) (lf 29139004497941)) (node (lf 64325255864371) (lf 7084252365015470014480) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443482323) (lf 1080977167783411784) (lf 16443482323) (lf 16443482323)) (node (lf 16712114405) (lf 107764957872188) (lf 16712114405) (lf 16712114405))) (node (node (lf 6107144219) (lf 734172511369134104) (lf 1098979471933243428) (lf 6107144219)) (node (lf 66524279119897) (lf 9298275985030361579536) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510321693) (lf 122604673597448) (lf 6510321693) (lf 6510321693)) (node (lf 70926889558125) (lf 1098993765584724050) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13221568645) (lf 3440913) (lf 7453313342881852227592) (lf 13221568645)) (node (lf 12953329821) (lf 963877534721294388) (lf 8560181056392919564330) (lf 12953329821)) (node (lf 15369543813) (lf 9298167905236374257692) (lf 15369543813) (lf 15369543813)) (node (lf 16040911015) (lf 1004410478975811604) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940485) (lf 3178821) (lf 765688906493804556) (lf 9731940485)) (node (lf 1433647) (lf 981897981551394894) (lf 8707773037675025088580) (lf 1433647)) (node (lf 61028197556295) (lf 8043744286519220420662) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 990883183862710310) (lf 1974385) (lf 1974385))) (node (node (lf 10268876933) (lf 3416479) (lf 1044916484390223892) (lf 10268876933)) (node (lf 64324987297813) (lf 7896017190651223769104) (lf 64324987297813) (lf 64324987297813)) (node (lf 47834326425623) (lf 1135039055815114824) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 909834889686761540) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 963877532842246168) (lf 990902974870536228) (lf 15944730714125)) (node (lf 1116998273120780468) (lf 8264961083723387158552) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778331) (lf 1004413776705437704) (lf 778331) (lf 778331)) (node (lf 141304224653533) (lf 5460866824533992112136) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 8707745983091911983112) (lf 13355786375)) (node (lf 1466531) (lf 1008906383028650038) (lf 9003074055346641010738) (lf 1466531)) (node (lf 1035941177349128326) (lf 9150666020136072118318) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621465828) (lf 122606686879780) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11745222795) (lf 3342675) (lf 7453367388276404027404) (lf 11745222795)) (node (lf 1974447) (lf 1008926174237950042) (lf 8560235117180634153034) (lf 1974447)) (node (lf 7583948873) (lf 1135009369000837178) (lf 7583948873) (lf 7583948873)) (node (lf 7986896979) (lf 1044940128319766570) (lf 7986896979) (lf 7986896979))) (node (node (lf 12282175639) (lf 123156241842243) (lf 8560280123490093989908) (lf 12282175639)) (node (lf 93694038668630720082395158) (lf 864770298124697616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2039961) (lf 9150593984532266614870) (lf 2039961) (lf 2039961)) (node (lf 13872528070710125199416) (lf 1099000917779185732) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 121506572230797) (lf 837759151358033948) (lf 7453250308979743342630) (lf 121506572230797)) (node (lf 138001260044443) (lf 1134990677303164952) (lf 138001260044443) (lf 138001260044443)) (node (lf 843843) (lf 1004384090159480844) (lf 843843) (lf 843843)) (node (lf 115457138689183988937637950) (lf 6789068426640514777096) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658034801) (lf 1062924286098178056) (lf 77978150488493595035746308)) (node (lf 86441664369572614215221262) (lf 819750800632234030) (lf 990883183661121574) (lf 86441664369572614215221262)) (node (lf 516155) (lf 8264961085922410414108) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 945860934504169484) (lf 7315726437) (lf 7315726437))) (node (node (lf 79174032212100) (lf 3440943) (lf 9003056017858387312648) (lf 79174032212100)) (node (lf 2617548809) (lf 1116994973108994106) (lf 8707854095871248138296) (lf 2617548809)) (node (lf 981897982089117834) (lf 1008905279020531764) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15772246187) (lf 120959097602084) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570256915) (lf 3228003) (lf 882786895388770324) (lf 5570256915)) (node (lf 133603213615283) (lf 5756068777307456864272) (lf 133603213615283) (lf 133603213615283)) (node (lf 12470404365078690807826) (lf 8265105220901695832128) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724918087124272316468) (lf 1004413779926663224) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12416393367) (lf 963859940119330832) (lf 1044928579017981988) (lf 12416393367)) (node (lf 66524279136309) (lf 8043744265628499492880) (lf 66524279136309) (lf 66524279136309)) (node (lf 8191345281055680184474) (lf 127556167467103) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599027) (lf 1062960569982378058) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1089541) (lf 9482761497348356702400) (lf 7231889363602151653384) (lf 1089541)) (node (lf 2214830105) (lf 1116988376039227438) (lf 8560280133385698639910) (lf 2214830105)) (node (lf 1597507) (lf 1008892084880998428) (lf 1597507) (lf 1597507)) (node (lf 1099008067021611204) (lf 860278798225293332) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 11476885643) (lf 3440955) (lf 1044912086343516172) (lf 11476885643)) (node (lf 10994736881380318601250) (lf 1135012667535679552) (lf 1062970465587003452) (lf 10994736881380318601250)) (node (lf 565261) (lf 8265006136212335362102) (lf 565261) (lf 565261)) (node (lf 7449960495) (lf 1004403883113906214) (lf 7449960495) (lf 7449960495))) (node (node (lf 10182836931262867980292) (lf 3252619) (lf 9002812830075578630164) (lf 10182836931262867980292)) (node (lf 29140480991253) (lf 8043483056850111528976) (lf 29140480991253) (lf 29140480991253)) (node (lf 2007261) (lf 1008923970718318664) (lf 2007261) (lf 2007261)) (node (lf 139104664461493) (lf 111057050353724) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6107389979) (lf 810737553325326360) (lf 127550328635428) (lf 6107389979)) (node (lf 8120639513) (lf 702645109585575960) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218715) (lf 860280996443275272) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329235005) (lf 1062970471157170268) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 882786900221427845) (lf 3277077) (lf 9002839845076273135624) (lf 882786900221427845)) (node (lf 15100813465) (lf 1080962877555081268) (lf 8560118010396182773810) (lf 15100813465)) (node (lf 56630687899719) (lf 6862999539014284247086) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266164902) (lf 990896931314827284) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171471) (lf 3293509) (lf 7453313345080875483148) (lf 1171471)) (node (lf 11142328850567594852366) (lf 1080977173353726030) (lf 8707854102468317904964) (lf 11142328850567594852366)) (node (lf 113813078204559) (lf 9150593966940080570422) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242088) (lf 1044957720237375526) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12147990677) (lf 3539325) (lf 7748515297854340235284) (lf 12147990677)) (node (lf 134702322573461) (lf 9297969740255699828752) (lf 134702322573461) (lf 134702322573461)) (node (lf 16577650887) (lf 8855401038958056620110) (lf 16577650887) (lf 16577650887)) (node (lf 16577880247) (lf 945863680263340100) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537050976269) (lf 1080953530968047640) (lf 1044950569250865188) (lf 33537050976269)) (node (lf 1116998273120764056) (lf 7084387477402337886232) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1827035) (lf 990896930509520904) (lf 1827035) (lf 1827035)) (node (lf 1153060609606975708) (lf 630578718649188360) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13355901063) (lf 3178789) (lf 8117459179931387346952) (lf 13355901063)) (node (lf 3154436103) (lf 1116992774085738550) (lf 1044936275599523896) (lf 3154436103)) (node (lf 57729259987013) (lf 819754093060210740) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355549880550) (lf 122607492284452) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 13892968591) (lf 3539287) (lf 9002893890470824935436) (lf 13892968591)) (node (lf 1974417) (lf 1117012567442522202) (lf 8707908148962381332554) (lf 1974417)) (node (lf 7583948817) (lf 8855446063959214129210) (lf 7583948817) (lf 7583948817)) (node (lf 16846332147) (lf 105015306321970) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 878287698908119056) (lf 9003056024455457079316) (lf 14429642887)) (node (lf 101717107957927) (lf 8855301925681393827856) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 8855446081551400173658) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456441) (lf 1004418178912763974) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506572181645) (lf 107212853280796) (lf 9002776811174164250662) (lf 121506572181645)) (node (lf 1126004372998013082) (lf 8265105198911463276568) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892581) (lf 860278797688422412) (lf 1892581) (lf 1892581)) (node (lf 2105567) (lf 7453151213295266594824) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1335429) (lf 8657969217) (lf 6789149491433807593480) (lf 1335429)) (node (lf 1564833) (lf 864786796906020910) (lf 7453367402570055188518) (lf 1564833)) (node (lf 1564859) (lf 8855274910680699322396) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 1004423672578670604) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3162419) (lf 6789068428839538032652) (lf 1138699)) (node (lf 7046750217) (lf 105564055601216) (lf 891820483057057852) (lf 7046750217)) (node (lf 614469) (lf 8265069185507607035956) (lf 614469) (lf 614469)) (node (lf 8389501029) (lf 129755190755364) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013707411) (lf 3539303) (lf 1062930883167944724) (lf 12013707411)) (node (lf 8929061901273753084066) (lf 684626313029550096) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16309248211) (lf 9150593972437638709312) (lf 16309248211) (lf 16309248211)) (node (lf 16712114419) (lf 990893079467360312) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268876937) (lf 1008895936393117712) (lf 1044932977064558628) (lf 10268876937)) (node (lf 3825655833) (lf 9298122862643030704144) (lf 3825655833) (lf 3825655833)) (node (lf 1810525) (lf 630578720997998600) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 1099000918181838922) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 8707628889501600137224) (lf 4630585349)) (node (lf 2214797329) (lf 819754099167117364) (lf 9003056034351061729318) (lf 2214797329)) (node (lf 680003) (lf 8265069172313467502620) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 860285395295158292) (lf 7047274567) (lf 7047274567))) (node (node (lf 1946263563) (lf 3350935) (lf 6567788564747913576460) (lf 1946263563)) (node (lf 12550758539) (lf 123156241842248) (lf 7453376426261984362564) (lf 12550758539)) (node (lf 7315628101) (lf 927841584031531062) (lf 7315628101) (lf 7315628101)) (node (lf 16175194347) (lf 882796792805621798) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268876947) (lf 3449251) (lf 8560117993903508357140) (lf 10268876947)) (node (lf 33538930286613) (lf 783705504831881232) (lf 33538930286613) (lf 33538930286613)) (node (lf 2007189) (lf 1008926169741606984) (lf 2007189) (lf 2007189)) (node (lf 2023543) (lf 120952655151164) (lf 2023543) (lf 2023543))) (node (node (lf 14698127515) (lf 837759151089598488) (lf 909834881834975268) (lf 14698127515)) (node (lf 106115288719513) (lf 9297942723055982067736) (lf 106115288719513) (lf 106115288719513)) (node (lf 139103053766813) (lf 105012487749640) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658288700) (lf 1098999263142862940) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4764803079) (lf 3424537) (lf 990866690986704904) (lf 4764803079)) (node (lf 8265006124671490523280) (lf 837769597188259894) (lf 1044932977064640562) (lf 8265006124671490523280)) (node (lf 98530627489893313900199942) (lf 9298023799943902789678) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274569) (lf 1044916484390510612) (lf 7047274569) (lf 7047274569))) (node (node (lf 5301723147) (lf 3260743) (lf 8707691942095406694412) (lf 5301723147)) (node (lf 16040452267) (lf 981902379597906006) (lf 9003074065242245660740) (lf 16040452267)) (node (lf 1071978770998050958) (lf 7600923351756606799930) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 141303419347177) (lf 1099000915765919782) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1677910035) (lf 3441023) (lf 9002893894868871446548) (lf 1677910035)) (node (lf 1098979476296319124) (lf 9150404794865009737744) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843415) (lf 9298167932724164952142) (lf 1843415) (lf 1843415)) (node (lf 9150697582724241866934) (lf 1044942878508122180) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85835946946058649289785356) (lf 1134996726496591896) (lf 1098999263142838308) (lf 85835946946058649289785356)) (node (lf 33539064422427) (lf 8265006119719660945432) (lf 33539064422427) (lf 33539064422427)) (node (lf 12987084341976450695200) (lf 1062954524547579912) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 8117197971152999383048) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1677795335) (lf 3326245) (lf 7748542312855034740744) (lf 1677795335)) (node (lf 56628540203047) (lf 864793393975787578) (lf 7453367412465659838520) (lf 56628540203047)) (node (lf 57729259986953) (lf 837768491569725492) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 107764957872164) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035172900632860393480) (lf 3490139) (lf 8117513225325939146764) (lf 10035172900632860393480)) (node (lf 32439284441139) (lf 1080987066810892384) (lf 8707908153360427843666) (lf 32439284441139)) (node (lf 925793) (lf 9298276008120105762874) (lf 925793) (lf 925793)) (node (lf 16577880243) (lf 945860937054306354) (lf 16577880243) (lf 16577880243))) (node (node (lf 13745439023113) (lf 878300893047848976) (lf 828753594659684388) (lf 13745439023113)) (node (lf 135802102669479) (lf 963849490866438160) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072694811) (lf 9298240000213807661152) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712114409) (lf 1062958376529264710) (lf 16712114409) (lf 16712114409))) (node (node (lf 990879889489084556) (lf 963877533110681628) (lf 7453286337776762372134) (lf 990879889489084556)) (node (lf 68723839311931) (lf 9150666008041444212760) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 860288693293219852) (lf 1876131) (lf 1876131)) (node (lf 2056383) (lf 9002677715489687502856) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1335431) (lf 17249050849) (lf 7453232278088559411208) (lf 1335431)) (node (lf 1564827) (lf 963865988708352046) (lf 9002893904764476096550) (lf 1564827)) (node (lf 11806208975238779568160) (lf 7600923335263932383260) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564517) (lf 1062954524816015372) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033287691) (lf 3326259) (lf 9002677717688710758412) (lf 5033287691)) (node (lf 7046897673) (lf 963875884313002048) (lf 1062957271447273532) (lf 7046897673)) (node (lf 6241738821) (lf 8265123228703135580212) (lf 6241738821) (lf 6241738821)) (node (lf 16980484331) (lf 134148203995172) (lf 16980484331) (lf 16980484331))) (node (node (lf 14161436819) (lf 3285391) (lf 7231871355800711905300) (lf 14161436819)) (node (lf 1482805) (lf 8855121781696298680336) (lf 1482805) (lf 1482805)) (node (lf 1728709) (lf 9298276011418640646208) (lf 1728709) (lf 1728709)) (node (lf 16443662517) (lf 1062950674377728056) (lf 16443662517) (lf 16443662517))) (node (node (lf 12416393353) (lf 1116982327450206224) (lf 891813885987192868) (lf 12416393353)) (node (lf 35737953542169) (lf 9150593946049359642640) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369947) (lf 666607518017028104) (lf 8389369947) (lf 8389369947)) (node (lf 16846119099) (lf 1062964973599031378) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4630683653) (lf 3211529) (lf 9002812823478508863496) (lf 4630683653)) (node (lf 6509830161) (lf 98966985834548) (lf 1044928579018129450) (lf 6509830161)) (node (lf 1728707) (lf 8855401011470265925660) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 105013293056020) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720907) (lf 3473729) (lf 7453232280287582666764) (lf 86321394720907)) (node (lf 1941675) (lf 136352529055816) (lf 8707755023276515573828) (lf 1941675)) (node (lf 1695823) (lf 1116992771199664182) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 1004413778718703654) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321931657349) (lf 3187075) (lf 891794094777925652) (lf 86321931657349)) (node (lf 64325255864341) (lf 9297942718657935556624) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443285653) (lf 1080987063388209224) (lf 16443285653) (lf 16443285653)) (node (lf 7986798679) (lf 134155384815676) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698111115) (lf 89620398800920) (lf 1098986069003108388) (lf 14698111115)) (node (lf 136902151184565) (lf 8855247886883911794712) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980353181) (lf 891817738707189768) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245789) (lf 1099005865245966440) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 79187223900077411688054791) (lf 3391773) (lf 7305793433487435923464) (lf 79187223900077411688054791)) (node (lf 352291) (lf 927848737836482614) (lf 8560172053591711318066) (lf 352291)) (node (lf 118211393151111) (lf 1116988373153153070) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584161865) (lf 1098983322371915796) (lf 7584161865) (lf 7584161865))) (node (node (lf 9731956875) (lf 3162451) (lf 990868890009960460) (lf 9731956875)) (node (lf 131403384971431) (lf 1080981571400237142) (lf 8560280150977884684358) (lf 131403384971431)) (node (lf 794703) (lf 9298023806540972556346) (lf 794703) (lf 794703)) (node (lf 1153054011731837160) (lf 891817740988891178) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5838659591) (lf 107212852977692) (lf 8560199058696801173524) (lf 5838659591)) (node (lf 1499191) (lf 7896044212248988041232) (lf 1499191) (lf 1499191)) (node (lf 15101255833) (lf 8855419057754612645974) (lf 15101255833) (lf 15101255833)) (node (lf 113643749955258445950943288) (lf 1062957271447494724) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127663780156267462668) (lf 810737553593761820) (lf 6567806593440074252326) (lf 85837127663780156267462668)) (node (lf 94905178124558541550600218) (lf 927825091357114392) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 1098953083654496264) (lf 843877) (lf 843877)) (node (lf 1007711) (lf 666607514057605128) (lf 1007711) (lf 1007711)))) (node (node (node (lf 40133852274697) (lf 3457321) (lf 9002920909869565952008) (lf 40133852274697)) (node (lf 127005875364007) (lf 927848738104918074) (lf 8707746009480191049784) (lf 127005875364007)) (node (lf 7047028745) (lf 864790089333997620) (lf 7047028745) (lf 7047028745)) (node (lf 16040960235) (lf 108858027065380) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731940489) (lf 3408225) (lf 9003001976861882023948) (lf 9731940489)) (node (lf 63225878470707) (lf 1135030262339436640) (lf 9003074085033454960744) (lf 63225878470707)) (node (lf 6510157841) (lf 1008911876090298432) (lf 6510157841) (lf 6510157841)) (node (lf 9224480056519836713138) (lf 1062972119552196658) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330320810210796666888) (lf 878304191582781456) (lf 990883183660941348) (lf 10330320810210796666888)) (node (lf 9076653869361651925158) (lf 1116971880478736400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 105013293342740) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956185273) (lf 1099000917913403462) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 270359) (lf 1008913529384468508) (lf 9002812839971183280166) (lf 270359)) (node (lf 35738221977629) (lf 6862999529118679597084) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892515) (lf 882810539720867852) (lf 1892515) (lf 1892515)) (node (lf 1958111) (lf 828737101985251336) (lf 1958111) (lf 1958111)))))) (node (node (node (node (node (lf 155653) (lf 8658067569) (lf 945830694041714696) (lf 155653)) (node (lf 188431) (lf 1134996726765027356) (lf 8707691956389057855526) (lf 188431)) (node (lf 11658900736126696767540) (lf 8855247889082935050268) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1990819) (lf 1004411577950584844) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432581) (lf 3309867) (lf 8707854069482969071624) (lf 84122371432581)) (node (lf 1035927981061849222) (lf 1008913531397734458) (lf 8117477220718175928376) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 927840484519903284) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 115461539381284) (lf 16040943787) (lf 16040943787))) (node (node (lf 1812111379) (lf 3539297) (lf 801722100888141844) (lf 1812111379)) (node (lf 102816619602099) (lf 1135039060579942512) (lf 102816619602099) (lf 102816619602099)) (node (lf 63228026216531) (lf 8855365002464456196160) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250681444) (lf 1004410481391730744) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 101715094462613) (lf 927820693310300176) (lf 93462515236900) (lf 101715094462613)) (node (lf 35737953558581) (lf 8855364976076177129488) (lf 35737953558581) (lf 35737953558581)) (node (lf 120410684874907) (lf 107764958093380) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 1044946171204460618) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1335443) (lf 17248952545) (lf 6567806576947399835656) (lf 1335443)) (node (lf 1826959) (lf 1008913530592428078) (lf 8707773021182350671910) (lf 1826959)) (node (lf 12953526433) (lf 927827290380369948) (lf 12953526433) (lf 12953526433)) (node (lf 16443613413) (lf 105013292859412) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 3522871) (lf 909804095509135372) (lf 13624254603)) (node (lf 32438747488267) (lf 1116998271643877440) (lf 990907372917112892) (lf 32438747488267)) (node (lf 7315480589) (lf 7084387493895012302902) (lf 7315480589) (lf 7315480589)) (node (lf 1957999) (lf 801731999512805414) (lf 1957999) (lf 1957999))) (node (node (lf 10182728842672787832836) (lf 3277173) (lf 6789203541226405904404) (lf 10182728842672787832836)) (node (lf 33538661834789) (lf 702640711539064848) (lf 33538661834789) (lf 33538661834789)) (node (lf 14832787605) (lf 1117005965339246664) (lf 14832787605) (lf 14832787605)) (node (lf 136905641205941) (lf 107758515421244) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6107127827) (lf 878287699444989976) (lf 107756703416356) (lf 6107127827)) (node (lf 4362543129) (lf 6715317487938654404632) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057693) (lf 860278797419986952) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558077) (lf 1044956072647655516) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 10000375941) (lf 3457297) (lf 8117396129536604045320) (lf 10000375941)) (node (lf 15100813469) (lf 981891933230809140) (lf 828760191998033970) (lf 15100813469)) (node (lf 125357547602052) (lf 9150666010240467468316) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781959) (lf 1004411578487455764) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537279629) (lf 3195205) (lf 801717703512834060) (lf 10537279629)) (node (lf 61026049810447) (lf 1008919577168183374) (lf 8560235113882099269700) (lf 61026049810447)) (node (lf 43435743043599) (lf 8265105215404137693238) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856946281) (lf 1004423674323501094) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147957909) (lf 3441021) (lf 1062930883168141332) (lf 12147957909)) (node (lf 93091568025198314593337364) (lf 8264952072126085890064) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672278) (lf 1135043453861691464) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 909834883244310596) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537051025429) (lf 981891931351760920) (lf 1044946171204288548) (lf 33537051025429)) (node (lf 9150449853405433594008) (lf 8855256894083166552088) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 778327) (lf 945860934235734024) (lf 778327) (lf 778327)) (node (lf 139104664527069) (lf 630578717038575624) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 9002893888271801679880) (lf 11208351879)) (node (lf 10773348927598900822020) (lf 1008913531129298998) (lf 882806686598266936) (lf 10773348927598900822020)) (node (lf 1035945575395639430) (lf 9298239972726016966702) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465828) (lf 105014769303588) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13892706443) (lf 3359063) (lf 8117450174931155845132) (lf 13892706443)) (node (lf 16174669969) (lf 1008926176385433690) (lf 8560280153176907939914) (lf 16174669969)) (node (lf 5302198289) (lf 8043744288718243676218) (lf 5302198289) (lf 5302198289)) (node (lf 8255332403) (lf 1062972119015325738) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282159251) (lf 734170311808974864) (lf 8707854076080038838292) (lf 12282159251)) (node (lf 93696104730989123407855654) (lf 7600923328666862616592) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711950489) (lf 9298167937122211463254) (lf 16711950489) (lf 16711950489)) (node (lf 136905775554793) (lf 909835989198389318) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88521223348365) (lf 878304192388087836) (lf 8117333095634495160358) (lf 88521223348365)) (node (lf 855786745484361882) (lf 8265069170114444247064) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 843811) (lf 105012755988492) (lf 843811) (lf 843811)) (node (lf 2105595) (lf 666607515668217864) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1106053) (lf 8658034785) (lf 1098953083654012936) (lf 1106053)) (node (lf 1319067) (lf 878301994572759086) (lf 1044926379994873894) (lf 1319067)) (node (lf 516151) (lf 7084387479601361141788) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 945832893937762316) (lf 7852597349) (lf 7852597349))) (node (node (lf 83572078723204) (lf 3457327) (lf 9003074032256896827400) (lf 83572078723204)) (node (lf 7046750245) (lf 1116999922454822970) (lf 9003002001051137835064) (lf 7046750245)) (node (lf 1053955576127045770) (lf 1080962874132201524) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 120952655151140) (lf 1941613) (lf 1941613))) (node (node (lf 5570453523) (lf 3260771) (lf 891794094777729044) (lf 5570453523)) (node (lf 102816619585683) (lf 6641512492847125954576) (lf 102816619585683) (lf 102816619585683)) (node (lf 12470512451469747699730) (lf 8855401031261475225664) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936101522781798452) (lf 945860937456959544) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 101715631349909) (lf 963877532305375248) (lf 828760191729549348) (lf 101715631349909)) (node (lf 4362543159) (lf 8265105194513416765456) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956933029675162) (lf 129755190755423) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 1062972121162809418) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 872488965) (lf 3162371) (lf 7305676339897124077576) (lf 872488965)) (node (lf 2214830097) (lf 1116999921649516590) (lf 8707854085975643488294) (lf 2214830097)) (node (lf 565315) (lf 1080949679992668188) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 1004393986301149204) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 3506491) (lf 1062926485121433612) (lf 13624369291)) (node (lf 10994736874783047434250) (lf 113262784528456) (lf 1098999263142838332) (lf 10994736874783047434250)) (node (lf 893021) (lf 8855301946572114755638) (lf 893021) (lf 893021)) (node (lf 7449927727) (lf 105014501015590) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182836931263069331460) (lf 3375481) (lf 828743699323617300) (lf 10182836931263069331460)) (node (lf 64324987412517) (lf 8264843985735028801552) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810581) (lf 1080981565829988424) (lf 1810581) (lf 1810581)) (node (lf 16980549813) (lf 115461539381308) (lf 16980549813) (lf 16980549813))) (node (node (lf 10537361555) (lf 878300893584719896) (lf 129749620326436) (lf 10537361555)) (node (lf 106115288719541) (lf 8264843990133075312664) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709890977949) (lf 860285394489851912) (lf 123709890977949) (lf 123709890977949)) (node (lf 68726792364093) (lf 1062970465587028060) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1105927) (lf 3293461) (lf 882780298319200264) (lf 1105927)) (node (lf 12953329809) (lf 1080971125033140276) (lf 9002839868166017318962) (lf 12953329809)) (node (lf 47833655336967) (lf 7084360467899201519662) (lf 47833655336967) (lf 47833655336967)) (node (lf 1908841) (lf 990873288258060308) (lf 1908841) (lf 1908841))) (node (node (lf 3154255887) (lf 3342661) (lf 7748461250260765179916) (lf 3154255887)) (node (lf 11142328850567594819598) (lf 1117005970372755534) (lf 9003002007648207601732) (lf 11142328850567594819598)) (node (lf 131405532717199) (lf 9150666024534118629430) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192107241) (lf 1062954526560845862) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12147925125) (lf 3359103) (lf 8117450179329202356244) (lf 12147925125)) (node (lf 134702591025301) (lf 7084369458605781860368) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430036119) (lf 8265123242996786741326) (lf 14430036119) (lf 14430036119)) (node (lf 16577781975) (lf 1004418178778546244) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129237020685) (lf 1080971123154092056) (lf 1062964968028782628) (lf 51129237020685)) (node (lf 1531963) (lf 8264979098121896673304) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 990866691188293640) (lf 1827031) (lf 1827031)) (node (lf 1153060609606910172) (lf 7231754255613330292744) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 13356032135) (lf 3227941) (lf 8560181037701221892104) (lf 13356032135)) (node (lf 3691307015) (lf 1116999922186387510) (lf 1062950674377441336) (lf 3691307015)) (node (lf 40136939708425) (lf 9150404814656219037748) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549880548) (lf 105015708942372) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 7600842263877932630150) (lf 3359067) (lf 8117477196528920117260) (lf 7600842263877932630150)) (node (lf 16174817425) (lf 1135026963804553306) (lf 9003056054142271029322) (lf 16174817425)) (node (lf 794697) (lf 9298167921729048674362) (lf 794697) (lf 794697)) (node (lf 16443662547) (lf 882810542271004722) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 783715955024183312) (lf 9003074038853966594068) (lf 14429905047)) (node (lf 101717107957911) (lf 9150449830861283524624) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626206978131) (lf 9150593986731289870426) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130745) (lf 1004423676470984774) (lf 16712130745) (lf 16712130745))) (node (node (lf 720662262378037388) (lf 927831143905607708) (lf 6789203551122010554406) (lf 720662262378037388)) (node (lf 9224227823600260169882) (lf 8265123213309972791320) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 1004393985764278284) (lf 1925349) (lf 1925349)) (node (lf 2105535) (lf 8117233999950018412552) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1597573) (lf 8657838145) (lf 747672308961034248) (lf 1597573)) (node (lf 1826977) (lf 95668450951214) (lf 8117450189224807006246) (lf 1826977)) (node (lf 1564855) (lf 9150422815860589019164) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 1044940126306500620) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885787659) (lf 3227955) (lf 666609714691473420) (lf 2885787659)) (node (lf 3825508361) (lf 107215269199936) (lf 909834881834975292) (lf 3825508361)) (node (lf 761931) (lf 8855364995867386429492) (lf 761931) (lf 761931)) (node (lf 13429788193594314408036) (lf 129749620613156) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161191059) (lf 3178861) (lf 1098959680723779604) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 7600743184681767469072) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14698569875) (lf 9298167925027583557696) (lf 14698569875) (lf 14698569875)) (node (lf 136905641320629) (lf 1044940129259290680) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12416393365) (lf 1008913528579162128) (lf 1098976173398310948) (lf 12416393365)) (node (lf 8120639543) (lf 8265123208911926280208) (lf 8120639543) (lf 8120639543)) (node (lf 6510321755) (lf 1004379691844468744) (lf 6510321755) (lf 6510321755)) (node (lf 16846315707) (lf 990907379560972370) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409392645) (lf 3293443) (lf 801715504489578504) (lf 1409392645)) (node (lf 4362346521) (lf 837768497676632116) (lf 801734196187250730) (lf 4362346521)) (node (lf 1614019) (lf 8855364982673246896156) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 860288693830090772) (lf 7047274535) (lf 7047274535))) (node (node (lf 1946296333) (lf 3375425) (lf 6789149493632830849036) (lf 1946296333)) (node (lf 15772115115) (lf 123158389325896) (lf 7748524331441874059332) (lf 15772115115)) (node (lf 6241689613) (lf 963870381587365942) (lf 6241689613) (lf 6241689613)) (node (lf 16175194343) (lf 1004410480183771174) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516339626131) (lf 3473785) (lf 8707691946493453205524) (lf 99516339626131)) (node (lf 64325524332597) (lf 8264925050528321617936) (lf 64325524332597) (lf 64325524332597)) (node (lf 16443482309) (lf 1080983764853276744) (lf 16443482309) (lf 16443482309)) (node (lf 8121147495) (lf 127556167467068) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627475) (lf 878304192119652376) (lf 990899676335603748) (lf 12550627475)) (node (lf 136902151184567) (lf 6715425574329711493144) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980386013) (lf 882810539452432392) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672121417788) (lf 1062977068226936936) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2617368583) (lf 3473689) (lf 1044909887320457224) (lf 2617368583)) (node (lf 1335331) (lf 878304194132918326) (lf 1062947375842558002) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 927837185985019950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 1062954525352886292) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3154239495) (lf 3293511) (lf 9002839847275296391180) (lf 3154239495)) (node (lf 11745419407) (lf 1008923975214694486) (lf 8117477228414757322822) (lf 11745419407)) (node (lf 1071978770998018190) (lf 8265006138411358617658) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175177961) (lf 122606955495466) (lf 16175177961) (lf 16175177961))) (node (node (lf 1677910023) (lf 3473791) (lf 7453376399873705295892) (lf 1677910023)) (node (lf 1098979476296319124) (lf 9297978747454954586128) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2040023) (lf 9150666037728258162766) (lf 2040023) (lf 2040023)) (node (lf 2039929) (lf 1044942872669577284) (lf 2039929) (lf 2039929))) (node (node (lf 85837127537679366701088780) (lf 1135014318682636312) (lf 1062977062656868388) (lf 85837127537679366701088780)) (node (lf 32439015923739) (lf 8855301930079440338968) (lf 32439015923739) (lf 32439015923739)) (node (lf 17248821469) (lf 1062924286098661384) (lf 17248821469) (lf 17248821469)) (node (lf 1056879) (lf 8559919828922833928200) (lf 1056879) (lf 1056879)))) (node (node (node (lf 40133852209159) (lf 3162407) (lf 8117477194329896861704) (lf 40133852209159)) (node (lf 56628003266567) (lf 878307492936286266) (lf 7748515317645549535288) (lf 56628003266567)) (node (lf 7047028805) (lf 8264979113515059462196) (lf 7047028805) (lf 7047028805)) (node (lf 7315742763) (lf 107758515421220) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956877) (lf 3539291) (lf 8560235083095773691916) (lf 9731956877)) (node (lf 30240126951443) (lf 1080987068958376032) (lf 9003056058540317540434) (lf 30240126951443)) (node (lf 794641) (lf 927847081589669952) (lf 794641) (lf 794641)) (node (lf 16846315731) (lf 990896933328093234) (lf 16846315731) (lf 16846315731))) (node (node (lf 18143619751945) (lf 819744752043212816) (lf 91263491948580) (lf 18143619751945)) (node (lf 100617327796375) (lf 981863889644355600) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 9298276037806919712880) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238713) (lf 1062958370959122502) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 990878240020267148) (lf 981874339434151964) (lf 8117369124431514189862) (lf 990878240020267148)) (node (lf 33539064504349) (lf 9298239960631389061144) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925351) (lf 1004403881369075724) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 747672307484622856) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1597575) (lf 17249050817) (lf 8117315064743311228936) (lf 1597575)) (node (lf 1826971) (lf 963877534318641198) (lf 8117459196424061763622) (lf 1826971)) (node (lf 11806492703664705601592) (lf 8265006121918684200988) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6778560549) (lf 1062926485121916940) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033517067) (lf 3424565) (lf 747674506507878412) (lf 5033517067)) (node (lf 1333096278577676296) (lf 981890282822516800) (lf 1098986069003108412) (lf 1333096278577676296)) (node (lf 7315480645) (lf 8855446060660679245876) (lf 7315480645) (lf 7315480645)) (node (lf 16175177957) (lf 134155384815652) (lf 16175177957) (lf 16175177957))) (node (node (lf 7748434236364146507923) (lf 3457393) (lf 8117315071340380995604) (lf 7748434236364146507923)) (node (lf 33538930286643) (lf 9150269686876188377104) (lf 33538930286643) (lf 33538930286643)) (node (lf 2007251) (lf 963883575726948424) (lf 2007251) (lf 2007251)) (node (lf 139104933028069) (lf 1062972119954849848) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6789122479188201341064) (lf 1116999919636250640) (lf 990893079265738788) (lf 6789122479188201341064)) (node (lf 66524816023605) (lf 9298167898639304491024) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241869853) (lf 1004384089891045384) (lf 6241869853) (lf 6241869853)) (node (lf 9298289549712696230074) (lf 1062964968028889170) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4630814725) (lf 3178765) (lf 828737102253850632) (lf 4630814725)) (node (lf 6510092321) (lf 107214463893556) (lf 1098971775351881770) (lf 6510092321)) (node (lf 1613893) (lf 8265123215508996046876) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 122605479100436) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731940491) (lf 3506497) (lf 8117315066942334484492) (lf 9731940491)) (node (lf 15906201741) (lf 138549404860488) (lf 9002902928456405270596) (lf 15906201741)) (node (lf 5302214727) (lf 1135007169977581622) (lf 5302214727) (lf 5302214727)) (node (lf 16040911055) (lf 945860936248999974) (lf 16040911055) (lf 16040911055))) (node (node (lf 99516339658901) (lf 3219847) (lf 909808493555843092) (lf 99516339658901)) (node (lf 33538661720085) (lf 7084360451406527102992) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269451923604) (lf 1117015860944044104) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986798647) (lf 891820491177246788) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698373275) (lf 107212584845336) (lf 945864778902454308) (lf 14698373275)) (node (lf 136901614280857) (lf 9150395792063801491480) (lf 136901614280857) (lf 136901614280857)) (node (lf 1135030266232520860) (lf 891787499385962504) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067180253) (lf 1099005860212703327) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 9597689991) (lf 3440925) (lf 7453367386077380771848) (lf 9597689991)) (node (lf 417827) (lf 963877534855512118) (lf 9002893911361545863218) (lf 417827)) (node (lf 127007486173319) (lf 1135002771931070510) (lf 127007486173319) (lf 127007486173319)) (node (lf 8121032777) (lf 1098959680724262932) (lf 8121032777) (lf 8121032777))) (node (node (lf 9731956871) (lf 3195219) (lf 1044912086343712780) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 1117010368419266646) (lf 9003002008747719229510) (lf 8781505959233624260750)) (node (lf 925775) (lf 963872580610621498) (lf 925775) (lf 925775)) (node (lf 1990771) (lf 1004411579963850794) (lf 1990771) (lf 1990771))) (node (node (lf 5838921751) (lf 95668450910254) (lf 8707773011286746021908) (lf 5838921751)) (node (lf 31339772796967) (lf 8264979093723850162192) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711868569) (lf 9150566962934502342742) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710259515448) (lf 1062972120760156228) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85837127663781805736230924) (lf 878300893853155356) (lf 6789167522324991524902) (lf 85837127663781805736230924)) (node (lf 102816351084699) (lf 1008889885857742872) (lf 102816351084699) (lf 102816351084699)) (node (lf 876645) (lf 1099000913752653832) (lf 876645) (lf 876645)) (node (lf 974959) (lf 6124985639985762959368) (lf 974959) (lf 974959)))) (node (node (node (lf 4899086345) (lf 3522857) (lf 8117513223126915891208) (lf 4899086345)) (node (lf 127005338427527) (lf 963872585778118714) (lf 9002893914660080746552) (lf 127005338427527)) (node (lf 1663051) (lf 8265006135112823734324) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 122608834625572) (lf 16846266603) (lf 16846266603))) (node (node (lf 10805715085) (lf 3440993) (lf 8707908114877520871436) (lf 10805715085)) (node (lf 92484965266054652776169490) (lf 1135030264486920288) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7583899665) (lf 1080969471201968192) (lf 7583899665) (lf 7583899665)) (node (lf 2007157) (lf 1098983324385181746) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345598996) (lf 864780748316999696) (lf 1044926379994693668) (lf 10330428900450345598996)) (node (lf 9076653869361651925142) (lf 1134986279256653840) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139091) (lf 14965792804) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018041) (lf 1004418179181199434) (lf 17249018041) (lf 17249018041))) (node (node (lf 778273) (lf 1080953531236483100) (lf 828753594928267302) (lf 778273)) (node (lf 68723839311925) (lf 7084360458003596869660) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990891) (lf 882782499154460684) (lf 1990891) (lf 1990891)) (node (lf 1958079) (lf 74770817515528) (lf 1958079) (lf 1958079)))))) (node (node (node (node (node (lf 286725) (lf 8658067553) (lf 990866690986508296) (lf 286725)) (node (lf 516119) (lf 1135014318951071772) (lf 882796790993616934) (lf 516119)) (node (lf 1564735) (lf 9297969746852769595420) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 909832137485139980) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 684626317392527492) (lf 3326251) (lf 9003001974662858768392) (lf 684626317392527492)) (node (lf 8486322024707295297670) (lf 1080966176089964602) (lf 8707773031077955321912) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 963869282075738164) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 115455096930340) (lf 16846250187) (lf 16846250187))) (node (node (lf 3422724115) (lf 3162467) (lf 828743699055018004) (lf 3422724115)) (node (lf 100617462112403) (lf 1135043456478969976) (lf 100617462112403) (lf 100617462112403)) (node (lf 50033618214931) (lf 9298086860234290741312) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434676557187077582389300) (lf 891817741928415288) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10268893333) (lf 927831143100301328) (lf 909820588183601188) (lf 10268893333)) (node (lf 3825655861) (lf 9150512881256066826256) (lf 3825655861) (lf 3825655861)) (node (lf 138003407790235) (lf 122608834625599) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615675) (lf 1044957722653294666) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597587) (lf 17248952513) (lf 6789167505832317108232) (lf 1597587)) (node (lf 8191210140627507527822) (lf 1080959579020197934) (lf 9002920926362240368678) (lf 8191210140627507527822)) (node (lf 17248559289) (lf 963856087936204828) (lf 17248559289) (lf 17248559289)) (node (lf 15906676933) (lf 81370236092436) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3359035) (lf 945832893064970252) (lf 11476787339)) (node (lf 58827831894059) (lf 1116999922857476160) (lf 1044950569250865212) (lf 58827831894059)) (node (lf 761925) (lf 8264979114614571089974) (lf 761925) (lf 761925)) (node (lf 7584211023) (lf 1004400584578973734) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182836931263069331474) (lf 3309941) (lf 801722101559345172) (lf 10182836931263069331474)) (node (lf 33538661834773) (lf 7600761199080276983824) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443400389) (lf 1135020364117164104) (lf 16443400389) (lf 16443400389)) (node (lf 16712114357) (lf 108864469516348) (lf 16712114357) (lf 16712114357))) (node (node (lf 3959644171) (lf 783715955561054232) (lf 111055640952868) (lf 3959644171)) (node (lf 8120705081) (lf 6862891440528599253016) (lf 8120705081) (lf 8120705081)) (node (lf 8389369885) (lf 747672311309844488) (lf 8389369885) (lf 8389369885)) (node (lf 68727329366109) (lf 1044956066809110620) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13221601413) (lf 3490065) (lf 8560117987306438590472) (lf 13221601413)) (node (lf 10805780625) (lf 1008905283517022260) (lf 7305739413381651562546) (lf 10805780625)) (node (lf 1630279) (lf 9298239962830412316700) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 909832138022010900) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537246853) (lf 3227973) (lf 9002812825677532119052) (lf 10537246853)) (node (lf 61026049777679) (lf 1008919579315667022) (lf 9002956971651933814852) (lf 61026049777679)) (node (lf 61028197523471) (lf 8265123229802647207990) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584194665) (lf 1044940128051331110) (lf 7584194665) (lf 7584194665))) (node (node (lf 99516339626117) (lf 3473789) (lf 1098959680723976212) (lf 99516339626117)) (node (lf 101716973740181) (lf 8855247882485865283600) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856248573974) (lf 8043744299713359953998) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 1004413780731969604) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537051025421) (lf 1008895936929988632) (lf 1062960569982205988) (lf 33537051025421)) (node (lf 1116994424628740248) (lf 9150404799263056248856) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 778319) (lf 945830694914506760) (lf 778319) (lf 778319)) (node (lf 9445872513900345131228) (lf 6124949611188743929864) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 7453376393276635529224) (lf 13355835527)) (node (lf 1368103) (lf 1080963977066709046) (lf 891813885987225656) (lf 1368103)) (node (lf 8486466157489704943750) (lf 6863008549512073887796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957033582820) (lf 122606955348004) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11745222791) (lf 3424599) (lf 8560172032700990390284) (lf 11745222791)) (node (lf 1581201) (lf 1080983768276009050) (lf 8707854105766852788298) (lf 1581201)) (node (lf 7584096335) (lf 8265105217603160948794) (lf 7584096335) (lf 7584096335)) (node (lf 7718199347) (lf 1098983323848310826) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642899) (lf 878285499884830736) (lf 9003001981259928535060) (lf 14429642899)) (node (lf 93696104730989123407855638) (lf 7896071233846752313360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354475983000) (lf 9150666042126304673878) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712130805) (lf 1004413780866187334) (lf 16712130805) (lf 16712130805))) (node (node (lf 121506840682645) (lf 864780749122306076) (lf 8560054953404329705510) (lf 121506840682645)) (node (lf 1126004372998078634) (lf 8855364980474223640600) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942187) (lf 76972189581324) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 7231790284410349322248) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1138821) (lf 8658034753) (lf 6272640657369000624136) (lf 1138821)) (node (lf 1319063) (lf 837765199141748782) (lf 1062940778772791334) (lf 1319063)) (node (lf 516143) (lf 837755297430192156) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 990896930777956364) (lf 7047258181) (lf 7047258181))) (node (node (lf 83572548509830) (lf 3506479) (lf 666609713080860684) (lf 83572548509830)) (node (lf 3825524745) (lf 1135009371618508858) (lf 8707908139066776682552) (lf 3825524745)) (node (lf 1053962173196812426) (lf 1116991671688036404) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389501035) (lf 127556167467044) (lf 8389501035) (lf 8389501035))) (node (node (lf 10134659219) (lf 3309923) (lf 990873288056274964) (lf 10134659219)) (node (lf 133603213631667) (lf 6715299469142098378768) (lf 133603213631667) (lf 133603213631667)) (node (lf 12470512453668770955282) (lf 8265123235300205346880) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250566708) (lf 1004418177973239864) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10805780629) (lf 981874338628845584) (lf 97860561813540) (lf 10805780629)) (node (lf 35737953558553) (lf 8855401004873196158992) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029609626) (lf 134153237332063) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599003) (lf 1098989372571549770) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 8117333079141820743688) (lf 1409359877)) (node (lf 4362346525) (lf 1135002774548742190) (lf 9003001991155533185062) (lf 4362346525)) (node (lf 581699) (lf 1116978477548503068) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 860280997248581652) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 3522875) (lf 1098955282677268492) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 117660831105096) (lf 1062977062656868412) (lf 10994736881380117200906)) (node (lf 761869) (lf 9150449851752004452406) (lf 761869) (lf 761869)) (node (lf 7449731119) (lf 122606687060006) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321931657363) (lf 3408249) (lf 7231952420594004721684) (lf 86321931657363)) (node (lf 64324987412501) (lf 9150287701274697891856) (lf 64324987412501) (lf 64324987412501)) (node (lf 2007237) (lf 1117010363385823304) (lf 2007237) (lf 2007237)) (node (lf 16443547829) (lf 115455096930364) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537361547) (lf 819744752580083736) (lf 134148203708452) (lf 10537361547)) (node (lf 101717107974297) (lf 8855139800492854706200) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980353243) (lf 860288693024784392) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658419804) (lf 1062972122370768988) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1006706695) (lf 3326229) (lf 891787497708158984) (lf 1006706695)) (node (lf 15100813457) (lf 1135006073083625524) (lf 882803388063383602) (lf 15100813457)) (node (lf 56630687883271) (lf 9297978763947629002798) (lf 56630687883271) (lf 56630687883271)) (node (lf 66527500755017) (lf 1004423673115541524) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5301739535) (lf 3162439) (lf 8117396131735627300876) (lf 5301739535)) (node (lf 11745452199) (lf 1135020368882270286) (lf 8707908145663846449220) (lf 11745452199)) (node (lf 1071978770998051014) (lf 9298239977124063477814) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194349) (lf 1062972118746890278) (lf 16175194349) (lf 16175194349))) (node (node (lf 6641530511650192507012) (lf 3383707) (lf 8560172037099036901396) (lf 6641530511650192507012)) (node (lf 101167217918100) (lf 819734301850910736) (lf 101167217918100) (lf 101167217918100)) (node (lf 118211661586583) (lf 8855446074954330406990) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 990899676537126980) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569877) (lf 1116982327987077144) (lf 1044956066809085988) (lf 51131384569877)) (node (lf 33539064487979) (lf 9297996766251510611992) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 1044940126038065160) (lf 1827023) (lf 1827023)) (node (lf 1139548161054703836) (lf 7453115184498247565320) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 7305658333200028598407) (lf 3260709) (lf 8707754990291166740488) (lf 7305658333200028598407)) (node (lf 6912663591) (lf 1135007172595253302) (lf 1098979471933276216) (lf 6912663591)) (node (lf 7047028807) (lf 9297978767246163886132) (lf 7047028807) (lf 7047028807)) (node (lf 1925227) (lf 12818284580) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 3391835) (lf 8560199054298754662412) (lf 1187857)) (node (lf 131954281660560) (lf 1135026965952036954) (lf 8560280157574954451026) (lf 131954281660560)) (node (lf 925769) (lf 9150666026733141884986) (lf 925769) (lf 925769)) (node (lf 16443662515) (lf 1004411580500721714) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026202252887867526) (lf 878297594512916496) (lf 765703198936973348) (lf 7896026202252887867526)) (node (lf 135802102669491) (lf 9298023783451228373008) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278171) (lf 9298167939321234718810) (lf 51133398278171) (lf 51133398278171)) (node (lf 141303956283625) (lf 1044943978019749958) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8117288054694580748428) (lf 927848736091652124) (lf 801731997163995174) (lf 8117288054694580748428)) (node (lf 35738222026805) (lf 8855446045267516456984) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990885) (lf 860280996711710732) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 8559955857719852957704) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1138823) (lf 17249050873) (lf 7231871349203642138632) (lf 1138823)) (node (lf 1269911) (lf 107214061240366) (lf 8560172046994641551398) (lf 1269911)) (node (lf 1564847) (lf 9297996768450533867548) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 1044912086343999500) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033271307) (lf 3277107) (lf 7453151215494289850380) (lf 5033271307)) (node (lf 7046897701) (lf 927847087293972544) (lf 990899676335603772) (lf 7046897701)) (node (lf 893003) (lf 8265105214304626065460) (lf 893003) (lf 893003)) (node (lf 139104396091627) (lf 129757338239012) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013723795) (lf 3244397) (lf 6567788569145960087572) (lf 12013723795)) (node (lf 8929061900174174208146) (lf 7895891089861657165840) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8929206034056095482002) (lf 9150666030031676768320) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549875) (lf 1044936275599810616) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805780617) (lf 1080953530431176720) (lf 101159096746020) (lf 10805780617)) (node (lf 66524279136281) (lf 9298140877041540218896) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057755) (lf 666607515869544456) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 990907373118521426) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2483134469) (lf 3326211) (lf 7231925392399170682888) (lf 2483134469)) (node (lf 6509830169) (lf 864790095440904244) (lf 828755793951522858) (lf 6509830169)) (node (lf 1630403) (lf 8043744272225569259548) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118569510) (lf 1004403881905946644) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1946263557) (lf 3408193) (lf 747674507984289804) (lf 1946263557)) (node (lf 8633913991695749628042) (lf 131952334995528) (lf 8117459212916736180292) (lf 8633913991695749628042)) (node (lf 7315431437) (lf 1008906378532159542) (lf 7315431437) (lf 7315431437)) (node (lf 16175194319) (lf 1004411579695415334) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537312403) (lf 3506553) (lf 9002839851673342902292) (lf 10537312403)) (node (lf 31339638464533) (lf 8855220860888101011472) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832672917) (lf 1117012562409111624) (lf 14832672917) (lf 14832672917)) (node (lf 8121147479) (lf 127550328922172) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111123) (lf 864780748853870616) (lf 1044942872669356068) (lf 14698111123)) (node (lf 136901614297241) (lf 7084360455804573614104) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101304989) (lf 882780300131205128) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792886373586534460) (lf 1062977062656868447) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4764852231) (lf 3490073) (lf 1062924286098374664) (lf 4764852231)) (node (lf 303139) (lf 864791194952532022) (lf 1098976173398392882) (lf 303139)) (node (lf 98531217821732469624815622) (lf 1008901980485648430) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 1062930883168428052) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5301723143) (lf 3342663) (lf 882782497342455820) (lf 5301723143)) (node (lf 16040452263) (lf 1008923977362178134) (lf 8560199086184591867974) (lf 16040452263)) (node (lf 8781650092016033906830) (lf 8855301948771138011194) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952557) (lf 882810541734133802) (lf 17248952557) (lf 17248952557))) (node (node (lf 3691192343) (lf 3506559) (lf 7748524305053594992660) (lf 3691192343)) (node (lf 134152566751380) (lf 7084387473004291375120) (lf 134152566751380) (lf 134152566751380)) (node (lf 1761433) (lf 9298239990318203011150) (lf 1761433) (lf 1761433)) (node (lf 66528306077753) (lf 1044957722250641476) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736280084) (lf 783715955829489692) (lf 1099005860212703268) (lf 85837127663781805736280084)) (node (lf 67623924949035) (lf 9150449835259330035736) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101304993) (lf 1062972116733624328) (lf 15101304993) (lf 15101304993)) (node (lf 1056863) (lf 8707493781512778776584) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1677795333) (lf 3375401) (lf 8560199052099731406856) (lf 1677795333)) (node (lf 88859811120685952352403462) (lf 102265520717882) (lf 8117450199120411656248) (lf 88859811120685952352403462)) (node (lf 4899512329) (lf 8855274923874838855732) (lf 4899512329) (lf 4899512329)) (node (lf 7449960523) (lf 122608700391460) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731956873) (lf 3318163) (lf 8560280119092047478796) (lf 9731956873)) (node (lf 63225610018867) (lf 1117015863829921888) (lf 8707908158857985982556) (lf 63225610018867)) (node (lf 925713) (lf 963875879145504832) (lf 925713) (lf 925713)) (node (lf 16846315699) (lf 1044940128856637490) (lf 16846315699) (lf 16846315699))) (node (node (lf 31337759285257) (lf 878301992559493136) (lf 882796790993436708) (lf 31337759285257)) (node (lf 135801968418983) (lf 1008885487811231760) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357895706) (lf 105012488036360) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114361) (lf 1062972120894373958) (lf 16712114361) (lf 16712114361))) (node (node (lf 990879889489035404) (lf 981891931620196380) (lf 8560090982201348735014) (lf 990879889489035404)) (node (lf 68723570860085) (lf 783712101901647900) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990887) (lf 105012756185100) (lf 1990887) (lf 1990887)) (node (lf 2023647) (lf 765686706262540296) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1204363) (lf 17249018097) (lf 8560036922513145774088) (lf 1204363)) (node (lf 1237135) (lf 981880387217866798) (lf 8560181054193896308774) (lf 1237135)) (node (lf 96718788228421268288241696) (lf 8855301932278463594524) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906709733) (lf 1062972117002059788) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 3359031) (lf 828739301008506892) (lf 9597722763)) (node (lf 1333122668064718884) (lf 1008911880586788928) (lf 1044943972181000252) (lf 1333122668064718884)) (node (lf 5033730061) (lf 9298167918430513791028) (lf 5033730061) (lf 5033730061)) (node (lf 16980517101) (lf 860280998456541222) (lf 16980517101) (lf 16980517101))) (node (node (lf 1220629) (lf 3482023) (lf 8560036929110215540756) (lf 1220629)) (node (lf 31339638579237) (lf 6641530507245635469328) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728661) (lf 981897974504865864) (lf 1728661) (lf 1728661)) (node (lf 16980582645) (lf 1098983324787834936) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269787) (lf 1134996725959720976) (lf 1044936275599491108) (lf 1269787)) (node (lf 3825639449) (lf 9150666003643397701648) (lf 3825639449) (lf 3825639449)) (node (lf 68725718605853) (lf 105012487553032) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 1062972121699680338) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 7231952413996934955016) (lf 9463472261)) (node (lf 10805813401) (lf 927848737702264884) (lf 7305793452179133595690) (lf 10805813401)) (node (lf 6778593349) (lf 9298140883638609985564) (lf 6778593349) (lf 6778593349)) (node (lf 15638257831) (lf 882810540257738772) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537246859) (lf 3522881) (lf 8560036924712169029644) (lf 10537246859)) (node (lf 1941645) (lf 138551552344136) (lf 8117477227315245695044) (lf 1941645)) (node (lf 7449731143) (lf 8265069186607118663734) (lf 7449731143) (lf 7449731143)) (node (lf 16040714415) (lf 1004418176765280294) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537345173) (lf 3375485) (lf 945837291111677972) (lf 10537345173)) (node (lf 64325524299813) (lf 810727102596153360) (lf 64325524299813) (lf 64325524299813)) (node (lf 1761367) (lf 1135030259721961544) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 891820484734795844) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618171440365453450) (lf 927848735823216664) (lf 990900775847247908) (lf 8043618171440365453450)) (node (lf 136902151184537) (lf 7084369463003828371480) (lf 136902151184537) (lf 136902151184537)) (node (lf 1826911) (lf 1004411577682149384) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 1099008059235991647) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10134560903) (lf 3490077) (lf 8117450172732132589576) (lf 10134560903)) (node (lf 1368227) (lf 981884785264377910) (lf 9002902918560800620594) (lf 1368227)) (node (lf 1035945575865442498) (lf 8265105211006091182126) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905372803303) (lf 1099000914557960212) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11745239183) (lf 3277139) (lf 1062926485121630220) (lf 11745239183)) (node (lf 1581231) (lf 1135024764781297750) (lf 8707908146763358076998) (lf 1581231)) (node (lf 647185) (lf 1008908577555415098) (lf 647185) (lf 647185)) (node (lf 7852679251) (lf 990896932791222314) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268893331) (lf 107214597963811) (lf 9002920916466635718676) (lf 10268893331)) (node (lf 31339772796951) (lf 9150422809263519252496) (lf 31339772796951) (lf 31339772796951)) (node (lf 2040033) (lf 9298140915524447191126) (lf 2040033) (lf 2040033)) (node (lf 13872496543863466164280) (lf 1098986074036666436) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86322065875085) (lf 819744752848519196) (lf 765703200144965670) (lf 86322065875085)) (node (lf 138001260109995) (lf 1080947480969412632) (lf 138001260109995) (lf 138001260109995)) (node (lf 942181) (lf 860268902083624972) (lf 942181) (lf 942181)) (node (lf 974943) (lf 6272559592575707807752) (lf 974943) (lf 974943)))) (node (node (node (lf 4899151881) (lf 3162411) (lf 8560235080896750436360) (lf 4899151881)) (node (lf 819750800901554310) (lf 963877535123947578) (lf 8560181064089500958776) (lf 819750800901554310)) (node (lf 6107553867) (lf 8855301945472603127860) (lf 6107553867) (lf 6107553867)) (node (lf 15906726091) (lf 111063492804644) (lf 15906726091) (lf 15906726091))) (node (node (lf 10805715081) (lf 3473761) (lf 9003056020057410568204) (lf 10805715081)) (node (lf 92487031319406406334308386) (lf 1117024659922944112) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7584096273) (lf 1116998268757803072) (lf 7584096273) (lf 7584096273)) (node (lf 68727597867123) (lf 105015708975160) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10330428896601853558792) (lf 878307490117713936) (lf 1062940778772611108) (lf 10330428896601853558792)) (node (lf 9076653869361651826838) (lf 7896134284241535614992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139083) (lf 12818571300) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712016057) (lf 990902975072010314) (lf 16712016057) (lf 16712016057))) (node (node (lf 221207) (lf 1080971123422527516) (lf 7231952430489609371686) (lf 221207)) (node (lf 68723839311901) (lf 810733699665920028) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 1004410478438940684) (lf 1925315) (lf 1925315)) (node (lf 9445859000902036996286) (lf 882780298319003656) (lf 9445859000902036996286) (lf 9445859000902036996286)))))))
set_option maxRecDepth 524288 in
private def p38081 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50920fbc26303ed4d5620a9354a667097c999544382fa23f4429c93310a551063248282a87f00ec220543d821232baa1dc5f70e6121e6499887891d3240c47448a192662282a1cc2b107c950de0d881ec924f1c2c22088cb124d50d60838caea867222443b5431909a249aa17c6470c7e1e02a16c06d0c92119aa15c2630f221e2c18c542981ce038c0144441885a1102a13c5f9003a4e3aa12c4150e8e058c1be54218b8220542e953e3a8420e949f14ba5874a0e345d254238f1e16cc3e5542197a20e4c654541f845e0fc4a0ec1a103ad506e30f866890c3230443053f7847a4fdaa0cc2470339505e3c883e6a82b18fc33454138d6a1acc3035411882a058c1bc540f91fa24c64998930a81b0eac1ca83a7177d502e1d583a71371502606281f4a80b5014a0481cf03a23f0aa04cfed03963f4aa03c63f0cc950167f28fcb039a414aa01c0610082021a657c42d007604a49e28440978f32bc5e35401835e02fc0f653ff90321a7c3e453fd93a201e44ce53fb97c201e45bd53f9954e0e944e853f78b8220542e9937b08414fd621c868b0c0d4fce88e90bd0396482a1f4c41307d14fc610682170339221e4598886995f0e941c98caea7df0854110819c978f2f1c1c68bd6a7db005400e8086a7d7018414253e98c8e190c3ff430184ba0c029f3c23f03394f963c883e8a6e720649b94429903a10a29f1cbc1071a2f429f0c041032602329efc25f0c7e0a029eec411049210a29edc0cd05990fae20983eaa7b3104c3c883eaa7af06c40f953d590061c0c3d9531b84b602541574c8199024c6c872849d21f14c6e640931b093643a29e9c4790c1e110298dc4a1190343c487684b321c531b625784ab09324afa5ded31b177a320463483a918d932061c7839719012ef698d8bbd176a0e445db53d1900a1eca9e7c4a3093e4b2a9e6c25b013a0aba465c8f711954f2e084803906864d344258128909b23dc42653c98db21b443ff53c787561c2a9e2c8cd109f22cc42753c38bea17dc3ce53238c924c8a9e0c61f0c7e4e4a9dfc7f30fe21fbc13d8381043e0b7213ec7f30fe209f416e44d38b92038426953bd882220a41288428a77720a42ec53b99012107a3e8c0c5017e1f440328028a76f184c018935ca76b185c33a825b012a4d7c156887f10d54ece9c988170ffd4ec621b85cf0b9a119a9d7c76b0ef61ffa9d6c2dd015203ac24648939276224a9d5c2472753038408053a7a74e0a541479176a74f47fc1459198a74b4e9430d861725a54e968dc861323754e8e08d851686cf10341b3483b907623129bbc40926ed4e8621b806701d6119a141c25f00da0b5c141539f814a122a9cec1b3035e122a9cdc40910224de49c09399916a22264a78888a72f084c1118100a72b23ec42dc94310b5081639c8204a7271e343c58606a7231a0c360538f84be0a0a9c6c0a509194c8e12f9322a717104421453898c421c7c33253878c421dd433253858f1e16cc3e65383834615da9c0c6a904d20b32980c5cf01d64c029bfc0a5091d4df63c985130b194dee45e8901920624029bcc40d071a4dde11e8422840b103413486a9059a08141b453758f1206ac1ec53738d661ffa9b8c5cb08261e6c3ff536f809211129b6c71f0f9507de37c811b062907d60fa820d03ed4dae1978107025520ee49e883aa6d31e443ff536790321f1a9b2c91710d94d8e472894f10a14d863d3870ca6bf095c01b8264a6bb095c9adc33f04c9231e46389179256245a9acc33f26af1ea438648339066249438653558ea205b41be53538da61b343ff53518dee1e6c18b534f821204aa9a6c61b068609929a5c2310416174c431894f11f14d2621986df0212143a9a3c12b109721bc3b7c91b10951d963b2876f0ffd4d160238444a687056439b934183024cfe3b0933d90ae240c49b533b881a055c39c836926731d8444f894f125902463c7858c811f0244006808ea66f1da499ac7790ffd4cc621c9330a66718fc1b8806905094cc634580af09194cbe3cc83e6822304440878226a6031afc26947d183be079405f8227021e4c023e7c7cf0fca1f42980c25f019200a40ef81e526014c66131834b263123560b183af033923462e784d2919f23dc46a482f905e233a003c007000a0ca446851878cea19cc8c3487f927621fa46fc83311bd4cb6319845491a30f3c3708302912f20cc44b48319062234243ac93b10e94cae44a888192562202422c91f1089059e0b3816b00514ca60b4816500514c9e0b0815f00514c963c781b30b194c8e0368284884310242105321814e0b4415b531f868e044c18a531d87320e841c38caea6374c6c98e83a307162efa98ed31b195e0e245eb531b873a0e141cd8bc6a633044c3778314a62f083c10b81f2a62b06bc0d9848ea62710e421a9313254612dc94a5313894a127c94d530f842208640f950dba1b6437c25a92aaa1b712dc25990daa6174c34987930aa18b4314850832d21c14c3e98791af063e495a986d30d066a0c741989194a6231fb43f281b107d14c3e1918339231d4c2e985930da61a0ca419f918ca61b468c192924ca617465c922832d24dd4c2669d84f516f14c1e27684f109b22e0a982c39b073a2742981c4ef09e61374690530180d2089a97fd2ff260200b4018908ea6034bfc7ed80371f854bfe017803500723f1297ec23d083d) (ReplayFast.packedGroup 6 0x1ed2a6ed4dd03ad4d4618b93510df21632a80c3790e960c5aa7fc20107b153f61799374a9f7044c18853b98ba64ee43d954f9914a244aa7bc5170a7953d628887ef0b1953ce21d84390b1553c60d881f0a9df1cfc1b354ed8032053aa75d4db030153a618b837ca9cf06dc11354e58fca1fa4a71c58f29c3086446854dfa8ce0762a6ec85f115951a60d0878728d20762a6dc8531071536602886352705535e20588a7106e0f640a882f106f9535610c858ea9a71fcc3e654d18b2e5082a67c245291551eea3d8422a99b1e6415a83eaa99701049d68028a9934ee42e954c7a0a6482c14591a8a9371a7ca4d54c58b4a4fdaa61c853298322e421154bfa0ae52f6907828b235952ee2db93d6a973093ca05c81b281552de0658836991f09144128c8ea96b22cc2bb54b387664ef2a58c421295f0764a56c85f11795206a4084409943206c65054ab835a06bc01454a982ae0602a53c1b303e552960d6813703e1528e31e8606a9431f9c3f787cca93f0adc160549d9036526e3c887cca933158404754978e921ffa379c6f30ffd0b2e35782caa92b1a2415b54938f1e16ac3e65491905a21ac132548f83420fc40ec545587fe5152a38c3f928e152360d0878707b5522e41285d8a9132024a43c421290b1ed4a41c91b116d520643988cca8ff087c0ce547d883e51ee9fc8180a8f34ca41bf54778f361642a3ac69d0c0d51ce06180bd005151c60d085a5046223ec42d80b503b151be0b1837ca8db0114064546b91da2162a34c7b528cf21844a554658e2e1f1aa31c1ab0aed51860b1837ea8bf01849c7545d8d721b6aa2dc63f271d51660cd808ea8af05640c0545590121082650c2450b7217625a4cb491941323e2db85d89693323c2788b48a8a706cc2c754518c921192a27c219020151360d1859f28971e142bb4ca1994213bc647544990261082a23c815084150e63108668924322fc490540d849e1762a05c5b50bb14fe642b88bca7b74eb404553d38b6e07ba5a4c2eb16914f3e173808ea7971abc16653c191be23229ddc7850ae94ee648d88fa910f221c43353ad80ba017c1135383906a21929bcc61f0cc94dce105890ea6db1adc26a536b802e021a9b0c619124d4d7635b86da92671e144995359900e16942e9534d8f66184c3da47d1808a1f429a5c5c126954cee21c93ac840b0e54102532d8c264d8297ec61b26b12f1e1cb933a92b3104ca1c4957894a4f3a4aac03327a5254e3c6937292a3502c9fc494f881e4f6a4a6d40d178d250e2e493ba9283097c9e0493d88124ee249dc257279524ce2e19382925710bc996492580724d3248fc61b26b9240e40a937891ef00ec9b548f3902e4db217ec25d05f9108e20484228597103c16542ab84b60aaa157c25b055d0ab612d82ac88a310bc2284457885e115a1b4c40d06d109de12c8276859b103c16642c9881e0b221b2c40d06c90d8e20683628553096c154426584ae0992181c25d06050bfe12e82fe9183102497e441f8812107a20ec4090839106e204841a8a1b10cc2864453885e114a22ac42f08a9142621985088a1710cc28545778b8615da431c8c110c522fe46088be915f230445748a591822292448c8c1112121f6460887c8417240c105485f9206217a459c90311e5211e481884690af240c42b400b9166002a439c8b310e5226e459889a906b23dc41a48e191ee238202dc91f00b5247648f891c911b247c446487b923e21ea44ec9331139239e49988e69237250c4a048ef928623ba454c9431151242e4a7890a906f253c41b48ed929e23b2472c94f11c9229e4a788a6913f253c44f491992362492458c91b116120fe495883e8d6324f435848d9927a2362434c93b10d120b649d882c91b724ec46d47e392aa1f8a489c9590fc524464a887e2921f255c3f1490d92a61f8a485c94d0fc51ac648c86b08c6f244c31b45e9921a17a2484c90b0bd1241e48485e890d3241c2f44867922217a2432c90f0bd1082e433820a90c721a4105483990ca082a41bc8630415016e41c805a801720dc0054835906a002a416c82d00154d6e12b861326b50f6620583d887b7102c1ed45798b8615e22bac5c30ae915162e285448a8f17142a3450f8866143a2e9c5c10ba5508611e9420a82f104ca0b40918b960242214c41108514fae12f93eaa7eb09849fa53e588264f929e6c3b927b94dde40a937684fb19e49e640e781ce09f29cec43927394e7e21c939ea7471be49d1537f88724dfaa22c61726bd4d461319350a6eb102c9ba538d88724e329b7c43526dd4d1621a9344a6fb172c9be532f88264cba992c5b326490b7620b82dc89af173c26b4445886a11122c4c5cb0b11124621c8490891710e424544898872122298fc263263d13462e784d0899f173c26744d58b9e13521bdc41506f50dfe20a837e870310541c043ed88260fb21f3c41307cd0f9620983e4850b097c142428184be0a02143c25f050d4c8613093208623098c188431584c60c5228bc43b0a2d09fe12f827e88cb10dc23245518b9a15421bcc41506f10df620a837c8633098c18c431384c60c4a18bc263062d0ade13082b688cf10dc2334463886e118a22fc43708bd118621b8460891b10e4246448f8872123a2c8c5cb0b2116362e5858c8b17172c2c5458f8b96163a98ac439262917662e485d8a85b10dca165425876e)) (q (ReplayFast.packedGroup 6 0xc6c1324a759cc200e40fb831b0a5e3ac430e8e9e8f4b213453a47079bd63b0473087a51d8e18440fb831b0e0e00e474fc26510e221346528a7594ea04aa6f5ce610f4a3b1c30881f706361c1c01c826510e2232c2948eb108ea1102555cdeb057e3b32383c7a503ee38ac555834d1d8e55ac7688ebd068e3a8c7568e610c220c6c3838e9f079e528c15f8deb006e55b2383cebd1cc207dc18d82b9057637ac76694450f5221bc48c8706aad7105420887551b0706541e44aab9cc21e9476382971d511e9673087a50c3a186c758852f1da129d60e78eac8f4b398453a803903ee0c6c13288710f4a3b44ab5884d03ee0c6c7308039194a04ac094822b04ae360c2098407082a105c20887270e5a346c5558cdb1962314ca9381a102ae228c10580d501a220d2abec52b1d8155ae3d28ed11cc207dc18d8a7500720994438884d194a04ac29585a71d813af6370956b1d45329608481071d7a562c75147a59cc207dc18d8a7500720994437891910e22134abe87a51d46041c3708e61007207dc18d841508221c2c094875502e20f223d2ce6103ee0c6c53a803904ca21bc48c8871109a19342098415082255acac58ead1d7a4d3c49d870d0e161e941fc8bc71949562e20984150237046c37c8318ab1319fc351558580861112abec1f70dfa29d408f8358aaef188c9a2556b8826105436e86df0632046c75e4a759c5639840fb831b1d5a29d4751834b1da2186cab5958504ca21bc48c957d2aed5616730802b007a562c758557d8f5614b476055778826105408983190dba39840fb834b1da2186c18d870caad729d47518413082a044c18c86dd1cc207dc1a58ed10c360d1c756831b1d9a1ea4ab5883310dd55ae7668e611da23ab49db95851b4929d653a8ecd2ad655dc6f5556b9d5a29d40fb8413082a104415c8e9f079e3294a51834d1d520e4c0a28bcaa9473b3475687f308261fb42088ed10f921ea466d4eb9922e1a5253ac2bb1d5a187cab580411cc207dc18d84130446104474f83cf14e629d4abe95892b163ac430e803d04ca21ac437887f112622c413e82af080a3ae4004879f0cfe4e3418186a30dba528c9b6558b8c3e1112001c003000a0abc9958302ab130f3c30f8e6103ee0c6c2ee85e70cde19e475c80a5091e5624132803d088a3ac2ac4c1f7063621ac437889311620c0c2018405021a169c75e857b1d8155f674f861f1d5a39840fb831b1bd600dc36a957d26361774337826510de22c4202879f0d4555f6730803710fe21ac48f84ab2af955ae7308da500623ab40fb831b2b120ae415f8e9f1d9a0f3c30b826510de22c420287a90f5a55ac76855899bd6562420984111bd636949cb80f116ad55de25c95771d8155f6abe8ed0ab133ab41e78e9f057612c47664cad9a2e0e5c65654f98e72549c40594f8ab0f1b84083958706022264449884d124604a41d4870aab0f0e441c79586a78f1b84083958906022264449884d12464f1c094558987260e54ac3c12928621c2aac2cead1d523b443f987ed082a104476687c90f5232c41c9819317b1560e3778312ab030fc463c557f8cea4c6a41fc83f10d955f629d8eb0aaf7105420881952aeb1ddc1e24bfb97fa2fec1f98c0688af11cc319805308ad55963f687f90a5e1e02ab1c63d08c931ae20a841118d62ee41c78c7aaabb246438541f78826105420895631cc25594751831303ee53ecaae86ef1d7a38ac6348ed1127605c41d29574aaf3246443755659cc25594ab18ead082a1044634841318ce1fcc3f6821304360f3c1f983f11d3e31bc5fc82bb05721f340f68ecd1bd655de29b84b71d6155d61e08ea8aae755841e1557182521dbc4378264aadf186c370956d8e16559e494887304c9558e20a84112ac60f0473095670efe066c76382991b4955ae29c8ec0aac7558c2088ea92ad6158cab3556b871a0e4c5db55698ac60f02ab3d563082a10445a483c3072a3aa2ab0c7ed082a1fe420895610f015596aae8ea3082a104418f832d1d52557c7685563aaba3a8c73083251d5955860ca83c0aabf1ddc1e1555d8826105418994fb0dde38ac76883431cc1556e20a84172ab3018413f555787fa24f2aaac40b0f0e242aaa9d55318f60fcc639555387ee0ff46685551aaa2554c69084eb16ed554e27f84e716e155465bc8d2309d234eaaa7cbff19220fe463946f38dee1bcaaa6c7870f69552e05a822d03b155263149344aa8f2094a0655458e6e1d622f4c8df0bd1550e0de879b0b194ee640393b8aa83036c06e8028aa7f06843c383d8928709444a1553d8e9e0e02a9dc73f02ba0da2a9cc5a503b154de0ac87370a8954d62d39468aa6721cc433553185e21bf41ab546987f251a2a97d32900520c1c1be552d8e720e5c3ad552b89f2138461a552989ce30b2a93c39702ae1ce41b4552582da1542a91c23703014b9e39b875ca57f32044ab92bf096e4b9a61fc5a10b46165461f5521846a0ff4404839b083d547e40487850b36521aa8ec4130362089aa8dc5ad0bb154660d883eaaa2f01eca5455158d7e03ac26a54ef82ba53baa89c4ff1a79544618d94fb2615511e11e9446aa1f136c27a84ed16e119ae3358b9b09e62e7aa86c1b127c919ae27a84f71ae1050e33585eb0cd904ce09981430051542e41c885302f154263128730aa0f01ec0c05505824608ac0eb55038f0a) (q (ReplayFast.packedGroup 6 0x105420994fb063631ac36e93191db638846fb870d0f5614b47074edb882a104ca7d834718d617bc2fb93191db63b8c3aa8ef70eaa10542088ef91dfe064c4a64ef98dba1d5497e85ef0bee0afc3348fb49def19a47dd4ee3ab16105498c841329f60c6c63585fd0dba1fcc10d870b0a5a16347d8937f09363e3a76dc415082653ec1a381f705120a2c6d74ead851a07da3abc7570e153a6620984170d02543a745c01f06313a1620b841105dd39fe33a86731dc64c1c7c14003879e000a73ccdef260e381a715c41708224e5c17742bd81b24e6a0fbc1f71c560af2737cca9072e33fa730c5fd056d36ae0848413082a562c18c86ef1f4120ee41d8440910f19e4443827c857b3ab415e88d791ae18443078e7291af3d4c30e8e8e857b3ab40fb8dab057a235caad8e609cd3228441c4e619cc23dbc7a98dcf08da014c01e8415082e09fc140957d002e17d43168ef70826105c15b8ee304ca3cd443583cf10fe20bc13e84551f0612ec2464e658bea1a8a712c35918d60d4246bc1f71d5a398474581f71d5a0af46d588d71c0300f465248d79d5a235c0fb4c6b882610545dec113063124ae0ac92e7119f4cf40be42bd857a36ac7398e8f119e398473c846b2afa2ef47348171028a24aa5dec415082225341e48e6c919f398473c8e8f08d61d54aad8d9f2afa00cc734872708823a6446486e12ab90af66d582bd1ce6233c5de8563057a36ac73988cf177a1ddc15e8dab1cc239e47398e8f08d631ac7364bbd882a10447008bbd078a39b2700cdab1cc239e47398e8f08d655ac7348171286a14cc71248cf9cc239e4747846b2ad639a420a84111d32233c5a487571cda0f140b88195125750d471248cfaad639a47308e791d1e11ac3f684150ff210443c095610782380471242bd9b56398415e892b082a104473288cf1cde556c1e18dcf052a3c52737c8cf2ad63bdc3f687f90f02556c6e7846d082a104448383c11ca238060b89434919f105420888cf2ad2105420883c2919f1fb43fc87811692556c14c8dd90eae36ba15ece65057a36ac73088cf12573dbc14c8e612945233e467846b08da39fa467c92b082a10444678e7f052e556caaf8dae919f041c14c82951e2a32bc20a841102e255d215ec8cf1b5639944958e6f057a11b414c8e0105763b8a700ce011e690af64958dab1cc23dbc23c82bd1db639847938e0188260f3c63942bd857a4c1c700849f1ec939be7378e7faab6373a737c2972ab636bcabd8d989ccb235c7a94dc18eaa2ef41e28f009b5b17f43984dab863655ac6d58e691b5a39b46e08e99065e241c7124dc19b560c6cab58e691b5a39b4abd8e25064e39ba6ddc82d107a02e26d6c31d1cdd36ae18d892b064a556c79a82991b6524aeab58ef70532556c6d64907882a1044ab948cf919e3d4c73988d7aab60a646da48cf9256398477c86e111ae233c73c82991cc23dcc24e89071b7619d49838eda919f235c4678e9305323702467c8d708d618cc370825d085a104c20a84171b56556c6cf805304fe0a0400b85f5056e399433a849d10ca39fc4678e85091936ae3708413082a105c14c827f0502556c48380170bea19d415b8daa9df33be4abec413082a105cac1827e9257104c20a841712563be4abe958380320c642fb8280aafb105420b827e9df33bb42548ef8aad7104c20a841706260c442fb8019050d3cf620984151ebe560c7764e8baad63cf42398e8aaad739842358479294524ae4958f5311af3a3c7da955b1b9e235c25b8e1491af235c24e8f82aa1f028c15b48d79cc23dbc2368053007a39847b78415082e0a04a8788d710e609941928f34aa1f17d4316938d1d0b12ec22a492b9d0a24ac745d55b1b6924ae4958dc1aab6374a495c49d1b764c1c49586751d1524ae24e8dbb120e1b9c4954dbbaab63702495c415082e09fc140955b002e17d46e2848f0af612cc6e54907893a10b4a87825d120e20c47308415082e09fc140955b009a005c2fa8dbb1b82123423584bb1255543e7308415082e18b4319828700c236eaa51d55b1b753a2eaad8daa9d0b09747308413082a105c14c827f050239cc73c8e991d26013400b85f50c5a10b423c82b71cca19d424e8e7f091a12ec4958831120e1b9c74284b30a463a2a983c413082e3ba634580af056d3ab60fb8ead082e10542f582809da300342224ecd8eaa0f147744ead9d5a07da763c1090dbe1432760c5c701b2082a587cb0f07222c4275ec86b10e220b442680b302553ac647088709d5b088c3fe8e6109aa1fb410984450086011c9cb8ea90a521762754d50f260e348426f8b768a4f1fcc10d85270a6a1632751c7f30436146c294858c9cc3105420b864900da0a1a715c415082e4f7a555c67f26fd07de0fb8e2b155614c47584deb8112369600b80c89557369476084b3096a2aaa6d2c1f70a5a38aa652d48104c91146319845094eb15ec9bf47a58a921c1e031846483ef329453a886f123207dc18d8e61007221c4426812b1b4a1c1c3d28ed08e0f1c1c0fb831b1d7a1c341ff8eac8f4b1e94abe4da59cc21e94760861d0c363ac429a8ed094eb398401c825703ee0c6c13289250c1218747688eb12b0a36923d2ce6104ae29d476889251cc2329401c81f706361e944384da59b4a398401c8deb0c22185c7638ecd052a3aa474fc7750daa050a6f5ce6103ee) (ReplayFast.packedGroup 6 0x42474c908d0c2e3b7a74cc0431d3241ec80680491fe60424015800f0cfe123c2b48ecd11b6143c2ef8edf98f24162766c043201a01247f9810900563b7c4248ecd02553a6602184a31d313b9e9d786689dbf0cf482c4ecd839a3a6629490869d2718f42314e5ba68e5112723c6df021207342b58e3ba69e143c46d88489c6711947f4489991c22262717c7f50db5382e1a081cb269d377e3c7858898f30cf40e5934704c9314e33f848c97fb1a2c24748cb903e1ffa44ac1990316089a22ac63308e6014c22a472b86d60a121e2c72b0f910bf63a89524855700dc0188fcc84e70acc0dc83e484df0434192830304de0992138c039079e041c157888310fe225c43583030bbe0992049cdab080e0aac01e861d04e2024c6f88ddf1bee0cac083826510d621c44398893109a04ac0e782731c1e0c0c29186e71c15024e44a8093064a0cac71d4093912a187401e80931c760994083886b10e2236c426812b0a3a14ac7968e991e61024e44a861d007a07dc20a841104ca21ac43888db109a024c1e2835d05fa041c095812902e255d478642fd83ee104c20b8f531c5e0f3c7494093807a18741328871109a21ac43f8873112a024c7a98e2f079e09f472387f304361474295858d15560bf2049c72d112610b420b8411020e04ac0e7852b0a3a3e54373830306020f3c1fc83f11dbe024c62948958c3a00f47198eeb067a0994438884d1f06073c2958ef4878b104c109821b082a104446542718c3a00f42098213043610542088357112a528c1388eeb1dfa0994438886f109a24641e288cb97f2319c63481f10b760fcc63743c59dd638cc46583c51de64d3c36f9318878b3bac71983c5039e146477a43c59dd638cc109821b082204b41e28bfd0a3207c21e2c171082a10441f983c4919707dc2098ef6878b0e3c766870e84e3187401e842d082610441e28e5b1e72041c132886b10e221cc42688cb025611040e78fb104e231c41ff8c790b6a13b463a427183822fe41e782711dcd0f160fb8413082a105c1e28e3b1ea63be471743c58dc2187401e81f7082a1044083939b04ca21ac438886f1126213448c830102521c2c1ae81710eaa0f1477f539b820e1b8430e803d27360992a51c8950c3a00f46f88ddf1bee388408382650dc24e6e435887110de224c426935792320c0c47b931987f21c327c1c12b021214747794f118c3a00f41324f0d8a3a14ac7868f111d3316746f74e55883e392e78a875c912b3e0c71983431df90bf672584b31ca90aae6d584071bf63bb40fb8e3f05fa0d747808107065600e4791931904ca17742ef86171eb23a6476b83cf060609a444a888105554c667768e3f020e0cac01c8871109a04a40b8841508220f041e4872706ad0bf6083832b00720afc7ac82b90c2e3c8c76b8265079e21ac44982fc84df224c435426d84b209b413793829f43127470d4f9b845e52c27c1c32d0656396a6f7c10d0dce143a626cec1121d09ce1e78e791bde041c2168415082e10440e783f907e2383c24e8e1b0f8a32c462982fb012707dc12c8413082e024a138c1f704b2104c20b841105f60fc4626809384e609c4433882d0cde024c15b4f6580120c0a7a9d3071d32391c24e8e549e2b22fc49c4ef9879e312e625826918cd3bde20b8e9384d2312a44dc3031136219a728c2350845015640784228017096404c805500152fe620984150822319c63483f117f137160c9808e880f101c6d5cde51ce612a415f8e9298d70afc3e4440785e207dc203861d0c363d4a203c1f71d5a31ac77b8ef91b56101c7108f27051237ca203cef718d63ab477c8dab1bbe00f41a1958b1c1635e40fb8259080d36ae6d58e50880f0a242034daf85123c526d5c03d03ee37143aa8f9b1b563e0c144828b1b5e3d941324f83867a3e0c7938f389f37562c1a181f704b224944378919057e1c2c36f84a91f353dce43989249b8b37147b94deb807e37aa7c7c011003e03227c1c413082a0c6c19b83130dde3c7a7b2c03f011e022c0b8804d1ec93dce0fb8289057e3c662548f189b8b00f420a84111b8a36ac1e483c302e20c6cab84f65885a07dc12c8413082a21ac438882d109a024c094812506360704188801101913716ac58413082a3d9436e86df0632004400c81f701160a2c6e24f65807a562c20a8411079205c449d8f2d057e3e6c97e957926b539467288f651c6a1dfc0fb841508220f240cd828b1b313dbe2f785f70cd13be60fb82891df136ae0818daa9df33bdc6358ead03ee0a2c77c8ddf01f6366277cc1f7007a562c12c8ef91af2382c6f98f271c420d0c203c40712493c9e20984151e4d3be60fb828b1ede0d0c77c4f6f81f636ba793c6ef06920c4a6d7c415082236bc6ec8dcf0eea0d241e14ef983ee0a2c01e958b04ca03ec6bb84071b893bde63582f103ee37ec71f8ef91dee0a2c79344078dbe042421981f704b2101c435887110de236c42689190a1a143c9a781290e161c3439b81590f0a167c0d1822b10061d849a1893700a222cc105882d013615da7b2c28903ed3d4e79e8f5f06923b6a793c0fb1b693be618d83431e793bde15f8f591e4600e4ac58f4908261054132887110de213448c8ee31ebe1bbc18c8011003e4d3c0e080c89dc71b7c9ab4c6b9d5a07dc209841529f60d1c6358edb85123c02635c415082653ec18d803d2ace)))) (q (q (ReplayFast.packedGroup 6 0x19bc244483d812a00dc2e585cf107a21ac77b8299052e0a3418d8dd71e3a3b3c0208191280603bc05c81c109163b8600f814e9db310cc43f886926361b9c36f83cd1df63bd47e04e319df21a2c8198e310d163b9425c84b71dc214dc76c5033910a3be2817c33f1ded3fa6089814e9fc70fd498c4fdf9eee50b47674f2d8322021a77ccef90a5a3cb27dcc6350c663ec6731942d1cf93ea611e881508463e569bd94209e5b3be47248529093e390a77ccf2d1df138b62e685cf0c6a18cc716942d1c893dce61785991a793cb62988f2d096a3dca7c3c5cd0b9e18d43198ebb285a3d9a7c1c5cd0b9e1eda7b9c4a31e8d3db62e685cf0c6a18cc75a942d1e813d5e02081911ea701840464f398b9a173c769942d1ef53cc608983169e5b3e04298849f1ea13c362e685cf0c6a18cc762942d1ed93be672784a31c913bde308935e9deb1bbc089834b062d36763ac88af926224320e6c6df1b3a4d3a005c6e1109e1864216832f11ee041c386870b0456068c0e683030602167c2ba83f902ae23c447a88a1115e218ca93800b29193bce47388389dd7056411b88071dcf510c2e94e3387564d0a70cc7550acd15062a08f871c3238cc24e8f569d3320349a54e5b80c64ec2028c051105938ce2a08f871c3214a42508fa89c3338cc72d8e18906720cc4644e339c663a647d44edf82120cec0944e998a823e1c24f8e989c6715047194ecd8b9a172c2e7848b0912007c2fe85168a83172c2e78541273e3862345c5cb0b9e02bc34584908a871bbc18b45418a8222147dc4541896e3d5c29484b91f5113163cf85bc8987150c2a084c509864dca75ec4f317cd035e06980d710593a662948f569cb70afc7dc4e478b9a172c6cb4e3389463e1a702c71f079537e61c083c69b931cb43e54d9da8621c32165c0d90595366e6cb853c9b33204c20e4ca5a9061eca41ac8351c312f2e37081070882230c46688c91126213c9ab4835906a365414c8de8906b37a401e8de91bf220d43078bcb1bc60cf46524d9788764e8a5e5cde9051a37b403093e092130b9c1e548879c0a50b46f648858b96173c433c67f091120d62e685cf08f211ac6ca8e050f6f018c230473b900e1eda372c73702b2203c1d484231172214c473893103021a062a384730ec119b63cd81bd07d5113e1ff83f91795110e4048785290d07363728787060507262d0875d02b7503c2e9410b80da5142059d52b2a52309202dc81926d10166106944e80af010c02b8529095e401a02bc0591d32016c059805706861b7c021802b001e511472d886b039a236c2878569091e14a4252907480af00ac02d8e990c3602cc63c834304ae1b7c0218433124a24ec435887110de236c42689190a1e14349a7870d0e16170c0ac81c90386073440187850e6e1ed44a2894911ce22cc2a38577012e20d402b820b0a523722059c05b1d32186c02c86df00860124015800f0166220408540b380b63a6430d80590dbe010c024802b001e02cc7f183390217042c13240b3801e0124021805900b63a64221802b0026004400684350165042e43588db0a1e15a42478feb0ad6113a059cd9d1b32042c30386f70e5602cc7ee410b8c36095c36f84330c5a042c2478feb02b60c6c132886b11b621a4240850e82b718b42fb8d9d1b32095c18b8315079a0dbc1b588871fba3f7c14683df1fde18e49d787ff0db219b2085c61b0dbe15a428788e310e6056a02dc1090092010c74c810b0092010c084861b0dbe00ac132886f12321c3402d87ab089d016e024804302123f9202cce990086012402c805b02123fac251844f8a523fb2059c28d1fde19a433386d1275d016e74c80590dbe010c024802b001a016c7ed8feb04ae186c04b80b310d6056e132810b867e3f92059c5f50cde10cc46d8869105a143429f844f1c65016e74c804300b6056c0858f730216186c1a1804300b6056c33786df005610cc47188670a1a02cc2278ebd124902ce00685f50a7e119402c804320ce128c0594275859e4e3a085c04300b2042a0adc25704b6402c3408ff680b70164021805b04ae042a02dc6130cde1b7c219815b00b621a20adc059008621ac492810ba006128c442405b805601642fa86df0086003421988db0a1a14fc232805b105a113c80090670686391c059c52920d5016e04b9003068602cc72d4059808619fc02c900b0086242202cc15b05e20034008802b0092010c22180590d1619fc33786df0866095c30d805b04ca0424085886b10de366c6cb8ff11fbe21fc434891925fa4ed498d870d0e161ab43c388030e6a244445483d882b7010c0248ecd00b604340848fe080b7186c006801100560124021844300b21b7c33f868b04ca21bc48c870b0e1a200c12b866f086621ac43488db0bea143c28685c30a7e1e142328edf0972016c294902e80b71cec12b8095276a20b420786ad02b6035413a844f00b61f8a76fd03320de0254227882c9d9b010c33f900b121312e4442c529200d016602c888191020cb41978fda91033f841a18ff880b30c6c345867f0bfa17d436f8433062e0c541e6841311023f6c8058ff702120cec12d80952afe3fec442836b11c220d47fa850d00b214fc232900091031a2c34386830cfe17d433782570686186c19c8d9d1fe23f7c7f1957f06d622047ee89090c6a3b9c7f74e99808601240158ff3201a) (q (ReplayFast.packedGroup 6 0x2c2a6f6cded0966386624e92a09bdb4a5c25092949ac717042e28d629bc70fbc1f88c02868b0bcc1a24dbf8d76181a6d4c5d9041a08442c787f111a136060568581091d32be3f487f10f8d31e62e594e697e3166c3c295032a3e25240fc94b4924f090c9c5483d834620f2443c23103ad20f611881d8906b08bca47466f901a4b9a328c905117e4dda318c039068607322f2c6e1060110be3778730855b00fc1564121807e0482156c06101f6021a069c03f00c20ab2039c64d0ca2378c7188ded1cc6147c75f861104ae034c21780730cde3b4c36f85311d6a11ac3188441118621a42f288351d9d19be3268fc10ca3034c4438eb508d618c4307844111922464466884f0cde3afc41e8ec50a563b4c32883411d5d194636f85c90b961942443c5291d8a20f624a8ebb1df637b444284b11d9d19be069851b1d6a183c318846b0a363ad42e685cb08764e8c753866f0b921474769832f0dc232bc493870582e23862337c5cd0b9604240838ebf1b2e3a9a318c03d1cc5034e06986308ca70d047774651a69e1c34262c1c1098918c62e685cf1f61179633786731e3a3aea069c0d3053236a22f1c36b0785040e42593b481a73e0c7948f830bc6221c73e80d30bee193430881028bc73e0c06985f51e3a3d9c15f84971eed040e41e81030bc300e463c41038b9a172c08181090a2e4da2092c65d0e15034e72d8e7d01a63a8409282971d55034e72d8eb700c208843fb82f101a60df414240d39cb63adc9f5945f01a639f22edc19b01190ab607d808a81a7034c01c832b0c220b0c75b85db110e0b3c76e809504ca21ac43f8893055a179ca1845db807e3adc090c06101f6066c04340d39d6e19347188de31f3e221a039c64d0c5a18d431980d300e636a472d81211bc63ee42ed8ea1065a3b922edc64d0c5a18d431980731b52396c0908de3024a3aac6df8ee4824b396ca0141218c6a18cc0398da901a618b475b8fb906560cdc75093ef1d5501ce31986350c9a194c7b680731c6220d44438fdf1db101ce319863517e23ce43298f6d08f200cc06985db0bc217242e5832f0882230c46688c911b6213c48c8ea11c8e4da40398109024a143c0e086510e0a1e7c2cf85bd1e1901ce31a863317e23ce4069832f1d42391c9b486531eda11e401985db0882230c46d85e10242143c0ba86330c6a194c7b68bf11e72034c1a081211c5a36040b985bf0c62178423c80330bb6110446188db065e3a8472393690a1a151c47588630bc617940d4807310593a862e685cf273538b623c80330bb6110446185e30bca013c416809901363e1c3458ed497e318cc31a86531eda11e40198d810c62176c2f085e30bca17342df85cf0a6638b4295851d08823c349b488c30212236c286850f0ad615bc7c3868b17e205d40b9854711d6218c027882d01323a825f8cf730c6a18cc28e93690a563c342f090330a6638b408486531eda11e401985db0882230c46d850f119a213c3bb85c9024a16643288bf09ee718d4319851d26d214ac78685e1206614cc71681090ca63db423c80330bb6110446188db0a1e233442787770b9205c409281c10ca23dca819c6330c6a19347558dbf1e723f0431986351d5636fc79c86531eda11e401985db0bc205dc295851d08823c349b488c3119a042446d884f0a1e16740924dbf81a60ce47dc46538c9a4d1c3168dbf0c6618d4329852f1e71194e069863306823ca2069c6330c6a18b4326903301a63db46df8eb71de636a432993478a62378a779c19b00863d4a329c02f0c6618d40698f6d0a364da431a863301a63db43168dbf1e52194c79c85db1dde14a47864eef839e1eac0e6465381a614bc7b640d3a81e00ec319863520660e0c6c086310bb617842f185e50c5a17342df85cf0ca63ce423a84411186233446d884f1dde50b49d88f83009a36a4a218ea71c8e0d249b481090a1e1434657812b105a068c0ac854702ea4d1c0698ef29ddf503c01d85db206618cc31a86531e7211d422088c311260e0c31885e10c5a3adca1893eb1b52510c77786ef06920c5400c8284a88700ec22088c311b6224c0838caf060205cc1b488a30a3a23a49b485470a1950c61ad836b1dde041c1804653a81e00ec3294d87807611044618893020e0c04a938cae9b0317342e78d87285a3602329c5db0bc2194aa07c6330c6a176c2f0864d1bc63ee4299803d1e72194e3298651124d500e75b93ef80c21caa9dac03902514e6e777942d1d4d4da62e685cf1d7e50b47b553578b92173408f93ef0acd4d1e2e485cf192614ac2cc8f0ca63300fc04650338c6a18cc75582971f7136fe2e685cf08bd36a62e685cf1b7e50b46d44fdf8b96173c24e939f1f0d3aae2e685cf1e1250b475548878b9a173c4434835857e378c71888350a6237fa7dcc5cd0b9e3ee27e0c5331bc53e7e0c880fb280539661b583129c93189c9a24de39c62378c72482bf1cb139267188de30b96173c24b8e489e3b172c2e780a509213bee2e585cf273d39269cf8e489df314b46f14ecd8736393e0be93f9083d38c677c88851c623b347278529096e390a727cecd1c6212e47274ecd9c6214b47664ea19dba50b47504ee58a663ce2766c531096e12e47a84e319d2e20f677c8541206638c42588e591db220f47668f9e9db317342e786350c663f7a41ec5cb0b9e095c308883d1db2) (ReplayFast.packedGroup 6 0x204c6a041dd87f657a4a5681dc9a07543c27984dd1a05328e2f686c0980b328c1ff8c04ac372b1c26c8ab4ac331ca465741d3845e0fecaf494ad03a531deb0c8c0507e231dab0cc3fb07de304aaebc5f92bad585e1fd83fd188d5856341848cac27195c84192dba5b611b496456118142027c113560f801a003c076560d80ce118ab05c2f329dd582610b837cac0f1a0c9c65605ab9e295ab01c3a90b464deab00c5b72a8d57fe2da95468d030ea434054678f0a167c0d19466abfb10ecaa18aeeabf723a445e55f989ce2f6a289c5b10a2557de2d781bea88b055c39c9444abeb1cb43e455f39e2a2302af8c5930a7957be31c8666abdb09a480f55eb833a04c40a09540abd308bc1fd841eaac30e74ab055e78bee17f4360552b82460feca95468182b21cdc11a880f07fe24f4a3e88b911ce24c4340552b8456107c45c88bd10a6217ca95546783ae519c9ea55e582ae1ce446755e387362d22acec72d2b3957861be837b02d24e3aaefc807024657362d295ccabbb23f42e955db875254843818e4aab73200cadc55d9823e0752adcc2312b71575e2ff86c0abab01140a755d38362574618283e8ab9f097c131837aab731004adc55cd8456174c47e88fb10a6216ca95d52b02f956e62d287032b72174aae5c7fd0ff607840a39541044d537681983f903425372ae4c6390cc536fe35e8dbeab8f0c2c1f455c58736393a289c5131db14cf699e8e309c9f08d409183fb1c9d1be6131843b0df2181aae1c30906f91d8e1c893b08e7f1cfc0ae87f10fea239c4508762ab83470423691b68ec71514a77850305e21bea3afc7630fa61d7aadfc7370ec10c3e18786faa5af419c96b8479256556f61ca93b0ab7708c459155b991fa23ec498891b0eba1f649ea55b7a8ce075aa64d4c92a9956b6498891b0e0656b2adac51b0aa13ade75b92d108de4af2ad9c5b328a5233e467875cab630c149aa55af82da0e02ad4c5190b21563611588030b4a532439d548f876a1e029cad3950ba53ad675a958d2b52475a0fcc1f9291d45ae8b5847522a556b63d887d90eb956ae03184d0ab530cbc1a19192ab4f11a48db55a5860a0d5aad1c3a9071e3332ad0c2411cb54d8e9b18180ab3f16941ff937aab3b16ec3e5559b82ae0e5cabc93b0ab330564ac85597860a4f92acac2170701564e0ab8f1cab231124ac7c7370a8d563675a9110978f195c5e3558b88f211cc8d85587822205baac1c739072e1d82abfc72f0c55536ea6d817caab7228c0ab955aaaf70464113557381c255caabcd33d030155d643f931aaae702840528e5b289e1342ab5c7ad0f524a32ab3c5110acd55861fd937aaabf0424286555d83024cf43ae555b90ae0602aa8c16d06fd2f1e4058bc6aa7f11dc844553989ca325296fd089259e11b496f4eb99d7221b299cd3392a75537e117940f87fe24f2477c8ef116d3fce3bf940e9103068ca6f9502878b1dfc0a141fb824605e20fcc8811fe60cac81d41db83b607e40ee41838fe21fa41e2417f830607ec0bf552b83fe075aa94c5670a321542a92c80f28f9547e5ea83a31a2d546e1d58bd4aa2f01a4142547d846a51f29cdd39b237212ac856550f9a22136c68254e7837a0fb2a5ad3a3238e46e424d91d0a96301b49c754a38eee0f2a99fc739267e41b2a47c8812019523611a9487883e515678a8760a78f1fc43f493c6a8a341c4845846b20c9513e035854d08c9511642988a112623c740be832f0eb9510e40187030eb950c60078017011950b639c815726e5503e3bb862a80bf018402f8380a33746648cd8ffaa807094c113536b801e4daa8cdc46d23354fbe0178ffea7d71cfc2248546a7c3044c18a53cd8222053a95dc47308f24aea9bdd42126f623029e3c5b50f8d4ed60a28358a7631ce43b053a3a74646d425091b2a747127425991c29d27018c74948af915e1d829cdc4a90962428a9c0c24103d94db60318462a6d31b840838302a68f041c2f2472b8bde17ac1b5872b00320c623e8c25f0fa12fc64048bf084df1b9c1374271864e09c299dc33b278d4c9619d95868eaf18343ab4ee386823b8a95cc2312a7141b611995169dbb105c99d4ea18c723b72705c1191d41270e11889c2907b166441e405b8826016a01ac0351c153b062078ec0a0b7103c9c04e2d8ea238b2155c03d055540ce1fc953e9fbf0914a8d4fc1845e51524aac42d12a9249612b8924918320544604fb981c24db27d8c81d27993b2e2e5932480e701cc7654f9f9f3e3ec454783f114093ec61f983ff13c53e7e5398aa907f2279a7c3c46f08ea46c27c1c57b091d3dce03193e09edb18843b994149e7318e431d87fe84eb18fc13a4f298c46561278ec73906cd3c36158866c9ddf16b4a674ee59706554276cc1b30b192e662fc85f10cc52e0e76c8b8309ca13f46a74b839db22e0c2718b989dbb19ec30f86069db313ec27c84e117093b5603382269da713b427884ef17313b3e68184e519f53b1612080dd044d3a9e7558ec51d4e11bc8304ec59d8a3aae23b8eaa9d8b3a9c82d4ebf87620a0275dc47123813ade234847525c13ad675a9261068644a275ac32d065645aa755c47b08e24ae2753c47508d241b26d7c1f7051a36ba750c21d0436398e37983169cb7173c07082269c6308d40be4e2d8a3a54924e1c5990ba527064e089c30c0d2c2e1178239046a))) (q (ReplayFast.packedGroup 6 0x3fd4a13873e9ae30a0c63586a1077a57241c1867b05c20b9c9d58d111ae2164c7d485292d1d407680e95c3adaa0a64145922a85071fc43f482832be91cfe35f87f504be5b1462f8dbf00d2570a141c7f10fd21cb43e5968b05060ec41c187f10fd21cb43e585932d6e1a8433d82e718d6016417095cb2c660aec62f95b707d65aec6888fa90aaa14a4296873f2d1e5a1c1ab568f8d824c0c3208ea685071fc43f4872d0f961a8433d82e718d65acc21b864105060b84b664ca78fe21fa4afa4c5f8c860a02605d6e12d212fae8fe903d0516465a5d6c0d929b51cfe605968f2d22204c45c88bd10a622845d6811f06ae0bc439f8c5f17d609a41b14c0b98160fc46534bad975a05f40ab815919895b36b6686c0ad1b1fc43f4968cadcb0c14a0b56e38efe4de2b66cdc90fea1af49d583c907020c241318606ac7b0d241c05021a0424684b1e900aa0435b34b1e828920415b36824828b240958f614a828f22fd575eaeb923123aa0a2c84455d7abae402c1469020abaf0a64b6655cb8482372402c810127524e040f980df2bae58f4ae556e192425a02689c0df020132ae689839519555b7e03f8180abf357e45ef56dd88f211b497046e5846a1b9280ed01d200e0a3484156dba1560a2c85f56d9849a10a27e3cfc7051a3f52b6bd0ab05264272b6ad1cf052645eab69d32728315206788861d007a5202b68c27907913fee7fd83c8ad9f18648eb51c5a38a0a4c8bc56cda2fe0a4c8ea4c6b8e5a1fc43f48c6aa2fb0d647fdc36b06ad3fd68be96c320123fd41488ffaad875b0c14b8289203d5b0eb619046a2fb5b3414d828f052a45f2b66d20322e60a4c8cf520385320a2c90156cb892612a483c56c98c2a183c8ea56c78c22185c30e92cead8b190c9c756c3851a404ab60d1b722ee0a4c7ff56bfa0620a3480756bd8dbe1c32b5dd6bb20aa3ff41469014ad775aec8d5829322e95aee145829924195ae632c9676ad6f18e4b5ac61f0ccd5ace28c83c92d630bf42b3569d87e25a72b57d6ad156613cc55b56ad89da13bc57956ab8d764dfc66b56a989b6348ab53d14f08ee3fba8c5d18b05260a648b7518ba3160a2c8f35689ad1240ac23a9030ad1311ecb4456a5ad4a415423a904cad4b11ec23b9298a72313249c8536180764d82b51c0391fcd588630a93a4ab6f56dcb1055ebabae58f4af54d119a225a8627984ef19f55a7e27784d9186957ae12381011b9257aab4ec1a11f35594e1179652ab9704d4ae5569ba1a6126494355b5ab6a159ab4cc47508de49c2b10d6292c4159de407967708454c0e9818d3aad2f30ac41a8cdead2b08d41178baaad27068c2cc8886ad23204c211568f98820fc4675568d8f965a2e2968358996732e42738cb2ab3b1fc43f4959c999333241c78beead1311dc920568784c636fab42c14b06b1344667e84ed1a215a0e1d48391135d5a0640986caa893204c365892128913726107821f020135c63f887e91b912f366b88bcd09e6168c6224d71917a2404a108bcd9ae213bc69e4bad9202217c2e98bcd283e2eb2b3fc6570d9559f6b3e84a7092a4a52b3ed2a109264a5aadbd629046a08bc5d64ced99da0fcc1ff8c1099db33b41f88c42aaf71e1c0d095b70f6933ceabd831898930c641ab4c1598920fcc1ff8c14989331241f88cf2acf718942174e4b9c9657a25b7d66f16dd1fee3fe87fb0d0a0adcb1f80a7044d4afe78e81ff07b132062d787c692af320495f8957097212d496156799682138459f56779e2a1d7ab3acb6f08022cf2abcc1592af24b9ab39c14b03e959c608f817cacdf2c8459183f916ad59b6348954cacd716d43e556698e320d5a611c3f507ee308aa33c40128cd077609181dc96430fcc1ff8b20accf137c6a756658e06200c11c839d2aae3c5497356638fe21fa42da8dc8acc308d41158b22a9bb048ca6e565f8cf61a8ab2ed12d248a0cac8cb565b8e360d4251cc6a10c0d060e3f88a390d3e060ca095649ac922f42b2cc5ab0f8d412e825846d24f9595eb2b965916da0e8c588565987360e7458e565796922cf41d48b0cacab04f41ac5609860a58241f456538e720e44a434b4b807e0222587cb4b161e0ea41cb8b4c96972db458e838f16a52c7e5a583fd07fe2c7a5a5cb3107f62d2ab28c20d0bb1593e22d806eac9b1fc43f487c89d9f3b3c5b4564b802600840644da5801a3692b24c3a318f551963f887e928c9591e0f9852d03d9591609a81ecac37586c26d84ed1559537617994dcabf35914afc8bdcac8b13e42718be4ac870fd466854c98b4a5322abdc7fd0ff6045cabd56419026107ab1fc0ab2c4958f62fd86010d8158ee407841eac6710dcb195639983a33541fc8d14ac6f1fc43f485af1b910d8e0ab8362ac6b0fcc60756338872575c66bc0e109a131de63b8c7f19ae0fd460f5631901a203c6885487901e521ab17c0dd00dd568e5e2839117a932b6ad18caca91b203ca46562d874656e2b15ccfd1a820ea45ef5629847a08c411b8ba89913324464585971911589e68c8401183d589634282b6aa3f547c63f56238c82117a651c5eb194532d668c8c1f07f2335a553c15902ae32d251cc71927fd26e64dc930516920ea44d649b994722a9c1d189b8952b2a5426c8a98982f0fbc1fd83fd182d58865e9822b1839393e0ac8e4eac3f0ea41ce8bb8ac3b053c29e550f901e) (q (ReplayFast.packedGroup 6 0x48625584a71d1a384414b82991e260a346e681211d85363e2e185c51a5135fe2e385c51a39149625585251696142c07c86091bce363c76f8f61005600cc01d88dd1062114424985f30be217b42df8d7f1b42389c73d8e8100c607ac052938d0052043c7bc4d8f8a4a146474345258a1603e42f68609007a3b7c25584931b1e0cfc1a185251e5629d47974d8f8c123802292ce0d0a4a37825a5c50b01f212a43048b4b007a3b7c6c74f1788a63dc26c7c4a71b1d2d2e5a58e909b1f12ac2498d8e9dbf11049e08f609b1f17b46c7861f1c2e3e9c7c28a751f31363e7d68e1d1f1629d47ce4b4b8c3e3a5207cc5ed0bd6363c7c8847708ea11a46e88f7126da513c03187070a923e642848b4b1b1612ac25384931c2e3e9c7c280f90b024dfa284c5c50dbe170c28488e3109e05c40c9819b1ca63c5c01d8ede96972d2c2558e169f23363c7aa846f1e7e11ec6db85eb0e0e15247a586091cea1b7c2e185c50a12236c49181251ee63902092c343024903e607c8e5a9ef300fc9bf84cb014a160411380f90191363e30f8d8f1eb612c425684971bfa3d3c7bc8f449dc707ac7208ee31e493de62f68a751e963d8447188731cea24942968e409ec31b7c2e185c50a113a6eba788e31cbb21cc4924e238dbe170c2e288db0a11363e30f847708d2363a6edc03f01f6155c0444d8f8be617c42f685eb095612a42498e1d1b1a3dd46ea8f8b271a132c01f8063289e4dfc052802918f2065c07c80888a17142c6c797531ec211d42548fbd0c3e3efa6c7cd8f2ea63d826c7c50b1b1e16fc23b847508d212ac25384a90926376c7de8f791c463ecc7df8f910c7a3a4c26487070cfe2aac2a5857f0ffe4d4c3e186a28a175d2c72e85c30b8a5d4c7b0803b0956129c25484931c463ecc7df8f910cfe29d47d181090a16237c46484410c3a3a6aba9d7530c4e3efc25685291f655d4e9a285291c4612bc7d95751813e029446844518b8e1714228574f8b861714084850a88af20bc22b574d904a4d72ba5d74b095612a471182bf1f7d5d2e2988f6086031b9c18057498f52184c34a53b19dd2234243ec26927620a7c43e8938a8eb10543a387fe9c671a64a3a4bfd846601e471940af815e2ff2ba2c06d2e895d0e330865f0c0d570641286b70bb2084426a523fa47e4904239902aab175d0cac595c0ae8f2ee403c8b3eae8b19242315743a0123ffc2359000ae8301fc03e8b0cae7f17d42f68668ae7b1bcc189556d8c3655b28aec079175545468b2915109364572378c6f50de21ffab9dc63f05095ce637586e90ffd2e4e3c883ec96b72e4c1f98b5aa79703649e5569387fe5a4a3a0c7430e82181ab9bc239071e530c8365735a98605f251cc69b14715cce41183bb124d5cc62238546ae5f0ef40a1572d876e5182b95c21f09a9563e0ac958eaa0f08cca8357298fa6108ab93c3a926ed1516357840f0b8622e445e88b511ce3b0448585730a895c96010848e8a9f153c0358464ae470ffc7cd572188be588cb8fc6450ffd4bd679c8662a507554c97a4c558d4e1aa462a504ba0964a0a75ac6591d695c7612f82dcae3713f42758c8480cf019c23052f59a020fbc67152eda5da4be42b592f4ae33058c0ce5717ae16133ab8ac6a912155c4e32b8760ae2304fc0f8570f8116017403184d4ae1b117cb85c46500ce2342b84c06301155ae61d396b8a8ab515421157078422086406293812c8a051caa0570587fa20246529520ae071a1c24457018772249ab7fc71f0f015bf638f96fb8b761f3ab7cc24908515bde2dd96398e5a1f3a683c6610cbe4e4a096c1630795049e0968005024d334e30f85f50cfa4ebc3324c1b9836334c1fc8d06988f0fcc6234ced99da58e2b7ac811100e3462b79cd3f19f60ffc6155699ad3249e4234927e8c63186c3184ee38c263b8ab64c61d2d9158863469620acc308ccb305631901658c2ac9c3972b25144e3c98512ab671e3cad955518ea25542a58c6492961130e2e384c29137097444d41c990060722b78c72d06b15bbeb778395074e32a2b77ccbb071a33fab5bc6cd2d6d5bb669d8d350b3230b2b75c4b1092e432a878d0f1095212c424b90e2a1a7434c25484b12191434e93d84ab21a55ba640685d2ad1b125c93942838e5a0a0cb4656e785220a5c8bd56e1a4024a24146919c85070bac14156d58022006404656cdac4a0b02653c6390c46199a141c283194d58de27984dd15894b0e1508879117143c6878849909564b0a878d0e9092643c2b19c0ab07ba04640df559d8026006c0464bcd8c721b02141c72d05052f1e1348bc68507598c14183830d1a066c3f887e90f96164c173959d0cf650c4b1b848f179a14b41ab86a105c258cc6a782630506066c35e8cd71b7e1c1c184855507912f36adb86a51a223ea469d930318165a4435e8cd70cb22f342aa8706ad6711a423a929e9a9f13bc27684d91a9d4fe69fc841aad3f0184b62568f8fe21fd42a882170b1916162c281be99575a7c65556879ae2072c8a750a589264292afad2b124220a348d755eba40e46941469298ab974b44146921aa29f442c88d828d229d46d686090af051a43fa6b8d0b921460a348734ccba42a46d414692c885070bacb3182829957309426e8c2c98d7093c9d442838fe21fa414195f48e7f32ac1c683a719950a0e6b886a118d60a0c17096b72bd6) (ReplayFast.packedGroup 6 0x3b7a092c75701f20004316857f087214b42ab85550b6216bc2298693024a35ec2df84a90956395c6f093530a961a3c7dc964a824b1a4c21c80010c5a142c07c87570aae15542d7812508a616c430c803b1dbe12ac23484770bb63ee47018deb1b791a4e28581250b6214b43ab8121000218b430c85bf1b16394c01d8edf095611a423b8e171ee237442a68f7888a7048407c85c10d461d2422984a91f6d114e33195c90d1e114a092c5b10aaa155c3ab862d0b0215fc2bd80010872048407c8f991062049433195c908a718f42294125887220c46c485bf024a03bc34948318b82152c3478f6908d22aca349c6b708a61a4c3ff41259b12049436984a91f391d5e07c8121000218b42bf84390b7e12349c68021095212ac70e8e171af21a3c9a985af0d451d26b568ab28c5b15fc0008439024203e42e385bf0b82154c2948f551b0a18b49c68ac51a4237f43478d4f09624d4c7ad462d8aa616bc294800101f217043168d3f0e9234ec35186911eb51d2607c8439000204842bf85810aa614a47aa85c10c5a2acc3478d850b6215542ab85bf0d6e1d5c3ff845301de1a4e413854d0996500a347c63b0e92181a316c50b0af6154c2948f4b1ec2238436f843302423d542d78555000203e42e084f109de1d5c3318af10d4635cc3168f5b0d261a3c43247578afe154c2948d8502423d542aa8557000210e407c86b7024a1f9c22985db8c7a19a2229d72b2a51049635b85bf0b823ce43ff87490a96181c7dc8992800317d433f81250af6121400084a9024214a42aa973f1ea90006090850b0b8e17147db8f9d0a523d6c30c8f6111ba20c42ed8edf000200cc2298dd526da3dd22edc46908ee3dd47498dd4824b19fc09081251f6e1554b9f412588a20492280c5531a9911462e185c10aa613bc69941258a16171c2e185bf0b82154c6b58d4d095212c42948d851bfa14647a58d331ec213c446d8b9512463ee4771854b12a616f2090c50b0b8616fc2e0864d024a1b1c25484510eae04846c2849709623d146fe85191e961404469854b0bb61a1c34187ff0baa3aa42428d3311b313c45ca45db8a9a36142df938d26fe132c2c0822703d23de42ed8db691a73d1434685c50b82234c9bf85af0b5235943d48f2491a7171c2e285c10bea1a0c469848508ce35242d68da491a7170c2e285c11ab2389c6ad450189521b1c07785c70b823d8446e88d90a0211ec07d8db68f4b0b84a584757824a03e43ab81250952234a228c125095211443d288d3895a3d3a3d2c451024a03e43abc4ad096211140238e1088a30494254845108de1d5a228c125095211443abc5291e7d1146092850b0952114446988df0a3214a473d412582420492094c67f0c0d048607c8121088a010c2948ec31b99048607c8445008e03e40908299095e379a092c12502521d5c285860d0f4a3b7c01e8e948f4b129c7ce85191f591d5e28584ab094e0afc3068e110a32383476f803d057e379a385c6cf0ffd192601b891e8c631adc26941299cea04a414c8db68bb70a6473a41299cea049428581291e96147c720892510d620bc2288f3f0f4a19241468eb28253142c0948e411ee63cfc22888d311be3d82094c6df0c1a171c2e0810900720d0c7b088e311ba236c42788d9124604a438581710cb2023c0778500824b11d423780f908f6048479f8db700c6142c0928f4b0a321e947a786491d66176c1488f028bb7066c25793191bf9049603186df1ec2236c49181251ee6390431885db1e0518c619d8756824b3d8446d89230dbe18340208e41024a39d2090c445268a56146c980571b8d03e628585eb01f2188c31381210c623edc237847b1eea375402180631d021c1a318c6310c4612b42948fa68c6311ec23785eb1bb618c46e38e230a363da2711c7071c4612c47064e238a4212b47114dc78a36371a711c5491f2d18c63048e230c61376e23d846f0c1218c46ed8e238a52388a6edc51b0bd6371c7b480631bb61c1a711c6df1ec2236c49184ad024a14c472646318a5212b4746412181f2142c09086311c4614a42568ec385323a32318c1210a1618c407c4e87903e1b6a318ce231d0e388c31885ed008e3b0c07d8529095a125c7bf938d1d931adcb874ec3895a14a46e64e878d8e3a1a748c06301193a1e2e285c11a5a154c69d4e238c62189c74a829705323c6c6ea819b14eb03ec04746318c4e18c474a84b11bcd18c631886271c3a12b42948e108c63189c30484b1095e3eb4318935f068614dc72b46318962189c2578fad10d6236c2908f611f3914960219708824303e431386231f6e04842588e16824303e43118e910c4e3edc2f6850b0242070425684971f4e3e1453a81eb1f32394c79b87a90c61048607c80470c463a443138fb70bd6142c09080a5092e3e12090cfb70b8e171406482e101f63cdc6e893b7051621ac764882f271e52c40268f1681f317b428581210a4a03e47ad84b1092e37f47a280a514ea3d2c7b088e311b621cc4918ee31cea24947208045019203ec6db93b71e4903e607c861f1eaa39d415f8dfd09323d14792902f10d620bc2288f3f1d0e3d2c73a861f1eaa3c948178e2310d53a1e2bd85491b1d3a062ab808c9cf73d847a54e278baa1b6a700c4ad1eb514960908f4f095a3d6c257852496970afc7ad4525857e37f2090cb4b0a4a04826d0c4a91f59))))) (q (q (q (ReplayFast.packedGroup 6 0x1d5c1018d650e2e1e3c3948dbf29c61214303851309aa19143478d2b0ffe11d42938d848a2717042e28b170002080c6b285c31ab21d5c3c782190a3a1632101cb170b82171410185131ac12d6e31286a28a2717042e284ef1a55080e3ab8b170b8217142e18d5900021f6c10181fd0fae2d6c61c81b30a26052c0f885c10b8a09045c684f11a55144e56b8ad50d6e36f428981b316ce1e7c37e8c970e621d0c32f937126ba339c34683f70f6224fc4a588a7117e0f6421082f31a1633145c5c3b5124d2d9e2858607090a163a5adc5c10b8a2c5c5ad8757128f169c7994757962e17042e285c31ab216bc2d88d651872251c3ab8b5b87fe0ba4685475780022c5c2e085c50b8635642d785b1128e30e46b285930dfa1f6c10187d70f66252442f954b0ead251e58b85c50b82170c6ac85af1aca000429a859315aa2b5c37e87db0fae358434884f70f5e2e344a380e1123a35dc2428b5b1ac61c4c39187411b7e56246bc4b5b8fc21f5c32c86ca962f2c5c594c52b00012c5e2a985d90496250ca0680010dfa1f7c2e181fd04121f5c2e28b17171634245f48d8f0abe01ec5ad8d5c962f1764125820d281a2ca458b4b5b8752557258bc94300021bf43ef81fd04121f5c2e28b67162e157c28e8b7317220244aa183a916b6362a594c5d9041a50341228b29016a13c400081fd0fae1714297851d1b120244aa1868d1a6254d466e4b298b8a2ca42788c269bc3170c2e28d0907522fa26edc4b109563d6a6eac3ad277937460de879b07d137361df93dc83bb0e6c0ee4dc78c7a1c1a6dec6250c421b6a6c6c47708e23cfa2edcd8d0bb63d523adc4231e2a1d6a6dbcb7709ee34ea6d4c0e10446087c2df87ff1b5210dc22c84cb0b8223746bd850a9b5315442c184ce9b430e0c9c54d8d88ea11ec6db4d899b1236326c9c3972ab935e62df8d891af21ffc2bf8d8d9b423d3a6bccd85095236326bbc8d11aee35ec35b965f1af1362eaae847b291936262538e009aff1af422c84d48923124423a846f1e7d04a621c8625025135ee00086250c5235dc6bccf8b09263d6a6bbc49709523d120dbc1b700512d2e35b95ee8b230864265859095e309049d448e3872e4cfa470d485083d237eb92860691a7216c45b8fc090cb133c26887f50f27087c2a8469384321642318c78f0b21049626784d10fe25352090c5890b161fc4a7040f9837a51da000c6310002171c2e285c111a6049407c8d491aa614442d78dde81f31a4c2ab855501f20004318812511a61704ab3812111a2133c10c84370b161e4c2d78afa8243049431895670002048407c85bf0fd21fc43fe86b70b124bd42948864824b18c409085c30b8a17040928d5891a718c409085c30b821a4c46981259a66155c2aa8bed024a35b2469c6310d2604842e385c111a634842ab855517ca04946a848d381f2000431886930b82234c46884cf01c210dc3c988dd956613c44c948d381f20004349879f024216fc3f487f10ffa1adc2aa851125ea16247c285291eaa597c24e8fb68d2717142e086310002171c6a48d2b0d26234407084f117191a4e2e285c10b8e352435b869290cb3e142498f548c63154c00088650b52170c2e28d290b8a170c2e38d4709de13c46ad8631171521962a985c30b8a219469484ef09e2356caa38b8a90cb000443294e51b5121962a985088f27133c468854908b208642c8850b8f261e5c303402b8d6e2342000c001024200ac7d3850b094e3d52285c02b024203e428593451c2d142e0008121005612bc7d3402b81f2142c43284a7095a12bc01595771695232e30d87ab067e5af2015cdfd0a6211146f0802b0a36379c706861b06863d84758826490cb000428588650a62393428d8e8d1d363e5a432c0011e9e12a42558fad057e38423abc2eb171914266bf85c50b82171c6a484ef09e2352caa38b7e89233dc42348f54824b01fc092445381c21352092c3ab10c9000600085c70b86171409284530b52351c69484ef09e2356c7dc8b8a88a7171c2e285c11a9234ac27784f11ac23ee45c64125800210e409080f90b8e16fc2e285c1024a15ec2bf8581092216a46a48ad51a56132c26484f1171a114c3ab8f990a121a4e2778d608a1317142e08ad501f216fc284874111951426090850b0ace14a47aa85090d251d5e31e944f044e091c2b3874126691a4e2e085c51a5612a423b8dd50daa3742229c1210a161fb434785290e0e361422980331aed1a3e2df863d0c8a362c3ff44918bea121422f41258002170c2e28d2909de13c46ad82eb1715000621c812101f2170c2df85c100020494248869326fe1224247800f004202a42228f551b0a37f434788d309aa1d5c2eb8d3309de13c42588d6b172a3d6c12093530f7a16f2469c5c30b7e17043f487f10d6e4bd42ac8d3309de35aa349c125000218b6056848e89231464092800111a61a4c05684910432085c07c883109aa116431648d38b8204942eb85c30422171c6a6820f0a3220c426a8459000203e4316c5550cd218b2432c7df03fa08243eb934090631fd426485508d27146429686928eaf153426582268d27142c09280010d2514062e385c30b821402349d37f091e02a434984ab1c191a4e25586190b7e37846bc803b044e3b7c2a684691c0518b609084ab26fe385a092c5530249176e23b8dd088a718646c48d7708ee) (ReplayFast.packedGroup 6 0x98416046e989521ba241fc60f2d9d02e601b8265107e02e2418c3a72a351f865f983a51a2d1f7e2fa85ed0cc91f6e2fd85f30cc91f5e30085f30d451e4e2ff85f10d451d6e130971c8eaf17d424747238e8e0df2389c30706f11bae3f883e88dbb203c0ac933d2b7d0bfea5581ec85533c8c20984170e2639cc0fb82a9079e3bb417f8f5f1e4e3b6a17fc2a9079e3bb42038e73006e1054209811b1e921b740fb891f10e2213401a8e3f068e3b6a154c6dd1ce6104c20a82a91dda046c2038f49006e0bfc1a38f270dd638fc7af8871109a00d217fce731db607da154ce7303ee3b6c15486dd1ce6105c20882ff122a1bac01b80311bf6024c6da82bf01f60d347ac82ef1ebe19d436197488dd71b7418d8e7304ca247c30b88d71ebe3a7c7ac42ff8dba0c6c73988930dd617742f38265000a0c0a154c6dd063639cc0fb886b10fe224c1448f010dd6179c18182ff001209a415446eb912621fc36e831b26360abc0498009069a1bac18146dd9ce607dc2098415082e1b743918f23064a312a391c6dd0826105c79183cf0e273b5c77482bb05723d0c7ac84a51bf51b767398413082a10447768f3d0236101ca7d83131e9200dc71f86dd12760d0c0b88dc12ad91bb62098415068e0c42375c6e11ebd1ba625584a721f1198e3b994388bb708d411c8b188b8f058c20a87ff28c20e041d783e11c1516fe12d8095105916462c885bf1ea23bec7c08e490b8d17562e685cf0375171e24b8fae8b7f173c2c885cb09264e7c7c045919c2616447c0888509623eba2c8c4991c25149e404839d127a22e4ad688b68a27189cac44501808e03221c5c38b05e61ce43c38501125a510a284c24303e1140644f88a7257d12462d28231277108260d982450b5a07c20fec7230e26181a090c241018a07ca000c5c50b86171c09080010a02351a0ddc63d08bd000600081bb0aa6048428441bb8b5200020dbc1bb036d000629384910b8a17042e381211a92000437e87df03fa08243eb8d212e8a144c2a4854b0a56155c2aa8be51aa216442ed80712aba0e0c1cb9551197d16462e385c30b8235345638ac50b7e18f428586630b1a086c9e445278b8204842e385c51a92155c2e081210b8e34842e28d4900021bf43ef81fd04121f5c5f285271aa214bc7168d8d1b2632fa293c5c10242171c2e285551a91144e2978000892335ec00086250c5217b4090938d0922000431286291bb5124670e84a91bf9048600081210ee2144c2c885270fd21f943f386fd0fb607f43eb85c10a5e147429584912a86163476c8d890872121410b82190c4a1efc5ad882719da17542ab8d7f0c0e097c1318af7153e2bec4fc83812d06169c34745d58b82144c090882719da171461c89471ac9144e2c881210002209440d85d529ca12145ad85128b2304842c886e90dd620a42a985611bc11bae2e085c30b221ba42e28d590aae0eac5f646e98b8617043758d330dd6164409085c30b821d5c3768d6f103a206468786e91ad51bb62c8875b127222fc496889f0dd604843f285c303fa08242e087931a1e1bb4b1d47938242170c2e088271ad613f41738b948eaf16443ad8935123a1bac09080010dfa1f843ed85c303fa08243eb85c10eae59fc6b547579032209c6b787571a1d1d6e00086fd0fbe1f5c3ae47578fca24b44978939113e246c45f87b10ddb555c1ff83f3193630f467493112ba60bc478e8cc68dd7164409087e10b8607f42e288251052154c6848d5b0dd234a432b8c0a8dd3000437e87df03fa1f5c363875a8b2304842c885c30b8a17046ac88211ab916462a981210002170c2e087711ad9149e09080010dfa1bbc29385911042206c41485530fce1f7c2e181fd0fae17146af8d091aba1ba472a85c50b8634241c18de1072251bc66146e98b8617141ff83f3186e4c44672468f8f66520cb1d45918b82149c2e18121000217146ac87df0fae1dc4347852f0b211a3e3b88d6d1032209c6b78d0f0aae2fb4aed871b193516462e185c11a6617146ac80010bde17dc3ef81fd04121f5c33185db00e2155c6b686fd17da557438d83a31935149e00086ed02421fa43f284911652550c76c85ef00021c5c29388252b12144a293c0010e2e17f42e0852f1b122d6c4138ced1e4a129c799451198562f740918c8a8923133c2c888d088a31e4c26a412196520482101c2b90cd904860008203092211642288b170b82170c0908ae30fae16fc3ef84c90a2204a4289c52f1b11144638d87170e26155cb9c8c9b1ade35b45f684112bb6343a248c5c30b822c5c090820300021bf43ef81fd04121f5c7168cc709221c6c3898557193635b46998bed071614bc6c6955c89232c5c09085c30b8212445718ae51b7e144426a44918002170c2e086290c4212446994451962e048429385c30b82080c00087df0b7e1f5c289871b0e2e1c4c3748557193635bc6b68bed2bb6343c20887ff0d6e11446b54513962e04846bd85c10b862b8c5728dbf0b82048458b85c30a25149e58b85c10b8604843f8851391a2144669980e111b1048610185130a220482289c203162e144c10c84cd29ea36a2289c48504062c5c00085c11afe144c3f787f10dd6149c3a482eb11b9149e21c80010c0e04a43148d788a27080c2df85110b1a085c10d88310ffe152c26a4203962e00042e185bf0b8a17046ac8ad715aa)) (q (ReplayFast.packedGroup 6 0x201c37e82370ba623ec48d87af0d1a23f449886fd07561d7c32682e7284e4fb478b4fbf94063c4c1d5875c9e2710dc21d87370e723c4a7dec7f10f061fbc40385c1086e10e421d819f042e08642a884d71f7a16944d28a0313b227cc4f78237081e056439b8c4c9f7b10dc3f7843b042e154410687e50f061bf42488fbd097650841ff88fd134a280c4f98931075219ba7dec01d0bf24e2c1d6828705ce0ba49f69387203931363578c4c9c3310d421c843b09221e0c3c2858915d627dc4e2958d1c324a5a7d9cda10a563eca284c1b10a113ede27a89669f67047c2e8843708723edc10c8fb29f6f174421b843903e208447d9c4d12c3538e6b9384ba9b4314ac6d0814b1c713ebe21b843b125657947d6cad305fa298271cc5a1086a10e48a6849322b136862998da0892312449dc82371349368640385d1086e10e421d8da1227a44ec71c913f2282169476b89a529e6162411b819f042e08643f787830fe2154426b89f3098627ba6d0c8070dfa174421a84391b423c0c8a691591f5a26944fb82370f0a174c47d891b093a1eba7d6c43922b210d48a688070dfa08c42e988fd11f624c448d849d0f5e1f643c28aeb0eba0eac4e24da1900e10dc21c843b01f253cc2c4820d042e1fbc3f285511b420fe41f989a5140627cc25d8159046e1cdc9c58383119d36864038a8d136a279453f873702b208dc1ff88cf1b4212ea7d3c9a1152a2b3a7d1c4cf137d3e7621b843909ce335c5564f9985ce12ea7cbc023002a16dc0644f9187fe33a27c5c7870f0a2a027c4c409081e3a7c5124f8595ca03e454246a78d4e1aa47c0cac71d2628927bfc5b713dd3de62db8a029eeb16dc4f54f73828a0ee41a74f7187fe5414a5695209ed311fc4994f65845e068c0eb47b38f0a20243d942af812e19e41574f61843a1ffa7afc74706f53d6e1e78303265609f27acc1b107c9095e12b8037012e5242339c2570c2e19cca9982649c9b0ba425d4c179c9a305a684c30506f60de43f78d089eab08d4407947a9ea30bac55c445788ae230a7a7ce9314593d2e11a83a52d2118c63188ae49e931fbc3e44f4594e20bf45704aa3881a103c5064a998b7606c40904a95886e10e466b497f8b5e377a318c439087618c225dc437087212ec54c8f43154613dc66b897e897712ec54a4f43886e10e473a4f039dae3c0c50345ab8b56377a74fc2e11d3d3cfe2d88e729e7b35e46bb4f3786e60a12799c9c501f226d253cc439087629e407c8ab09e5f5b5c14c96da9e5710dc21d815702b23c9e53282fd15ad243e48787390e6e3c964bb82fd13193c8e106938a9e373c6c57c881116013c6e405880d15e93c5eaeb901d0f5a5aea78ac24308513a7e16f8e9e9e073c0c57e4f1393c20bf44f94f038b322bba780c3bb27793bb621b843b05fa27cc1d983b5134a280c771c80b1dbf19645fe4ddf887210ec6ef4edb89ea137c5634ed79dae167c2d28ae49daf27ec2cb89f69d8702d46b14e9f85c63a7a75ec14b0a793ace18283508b5b16b47394e9f9d262a6455184eb12fd3a6e1fc954c9d2b15ac83f4e938d7e10dc21c80eb09ad3a3610b820f03e13a0621b84390d6e135a73dc11f2e6939d635b84ce9ce706cca794e6988e64ada72bc3050e4539563a3837b285e5782729c23f2a3939361ff8bfa982f2fec60b95809c83390419f8d769c83390488a8329220939061938341232938fe3e187bd0ffd37366e692789c770c141e54e278a9214f2711c6450ea21c1a70ec3b32821385e1f9954c9c2712dc24f8f889c23205cb7f47458c8a1d143834e0d8b0614f2701c4e11939380633d867d0ffd33c60ab83972a4532d633685bc988f0d341e5462b8e4a18aa609ccb5188e304c1ff8cf0988f0fc46234dad9b5a46e424991c69b5b12a424b91b28e3b17b46d6460bad8e5b248dc860b236d1c46388871d0c0d37f664e84f5168d038e20b80e3015a089a66dc40119b537ee4cb84df15912ca65948dfb21f937ae2548dea9bf72ca425490e69bd7125c9604de7879e47da6f0c0e101b612326edc6e10605373625590d09b8312ac84f4dbd879e3d941574db582b24d8cac74da981c200aa6c9c39518d1363e0b195169b1b1d44ad74d8b84925c626c4c017001e022a6c2c6870afe123a6bdc57f2e0535e6196833f0686449a6bbcd7706560cf492b4d77a28e0c9489541c3838603ca6b6c7472e5935ae39b97129acb055c73495929ac706841fc81d89103167c4404d618d6e116c26a4d5f90463732606c38f29512fee5fd8c17184630326aec0ef05dd356e2e694969aa31bcc18c4d4d8bde1a8a6a4d3171bf10d9645083649a8f0b549c744d3849e029426987fd0d7a55ca694ccad17e5343e08485e1067a177c71d4d0b881a055c4314be59a162fbc26e8be49a17136c75e4d09842e0fa2674c8090346167c7cd4ce78e960dfc1c08309079533963ec83d899bb1e54ae34cc7900a59b21c5c3f707152e2e4118b8a998b06cc2d99385057e07ca661c3a726ed325e2fa85fd062e57825b3cb67220212a48754c4b82fe30e611a94c2986f28f45a48a3f2b32290a5f6c4350f2643c25f4c4af095a43a2180c10d06012e3624c84ab23652d9e25584b125a52ca625584b1259d2c5e3fa969f06fd251e33f848e926b4a642379292922b561c11348d991b2432424990ca91b312ac24c927291af) (q (ReplayFast.packedGroup 6 0x8bc2d384392a0622044a4894b016222cc45f8bed1ed2537c7a183a91599115653c8ad30d022baa0ffc8d30975069e21c843b1e6506960b984bb034e216c45b81a4834f05cc25d88090b4e10d421c8835016243c43468e9b129622fc0d2c95129bd05ee0b984bb07fe202411785a70382272457c83a9083e22f445b885f123605ec5428ec3198e26541758af482f710d421c843b01f216f45728ded2a0505ce0e080b78046005421c82e905ce03245f64051886a10e421d85d102e6069402881c1034e02dc07c85bd0a7a047c0bd845515d502de0d381a500a2169440382310ba623ec48d885b11f2229c0e0817303fe12ec1ff959f2c062a343c38d632066507c248934d016e4c920ffc5a5100e08c42e988fb10b617a408f820705ce0ba40ff897a8bd3169440382310ba623ec48d885b11fa24c44508603004e10dc21d85e9151a193c1a9831905fa29fc17483ab1512195632c95be8c9f106474f8a11075a295413495268bd30fe46b18e9b0d1a4c4a25fc3ad060a0d4a22ac5a5100e08c42e988fd10a610dc21d83ab02fa3bac0ab8fac840f0fe4a0e41ff89fe2a220d4c43708763c920bdc5a5100e08c42e988fb10b65a4c25d817b05ce267427f82e9160105ee2d288070462174c47d885b2d2612ec74f878511fa214c0d4817b03fe055c1cb817c83ff13fc1748a6882f7201c2d281a30462174c47d885b2d263a7c3c284bb0352075447e8853086e10ec17e82e903920564078817a839313fc56d41a983520b9c17489988353201c2e989010b8210dc21d82e712de103c354890e834f069402881730b4a201c11885d311f6216c0e085d1086a10e421d81a712ce3b0c05a89b501f227142de81a32bb214f20d3c4370872136c66b89be80a301440a9c4ed13790146028812589da2aea082c4db1599014611b81a5100e05cc2e885c1086a10dc21c843b00a2214442988e511fa174c2c9853d02963c4c76b80f929e6162409289e5042e1fbc4f795550aa212fcac789f280a306940b984370876014417e80758ba2159a028c3ab046e201c2e0842b086a10dc21d80750a7a164c2e988fd11f224c402888ed19e206044f0895f02a207fc103815902a616c452e8a610aa21e14a2593bb0e66242c24081050eba1d84317850d0e0217a203ac11f029605f40ab89e080a3201c4508051039a560a028c80700a20414473831b086a10ec4f0814b0a7a164c2d88a6100ea0424017812b109220bc46d850d2b1e56fc26d8454820b1b8c37f875c80eb08dc40385d311f223b421b8439087605f4775815103fe2974a25855108fe29643fa8a5b00f6135c070897680a3228411b831b086a10dc21d805102fa055c4f0814b2296455c2368a5880a308dc403842b086a10ec08f802f0a7a164c2e988f90c9e04140958849112601440e481ab0352069c4af882d00ea29620d3c7392b26376c3ae4051885610e421d80f90b6227944ad89e1034e0144a93464f91da164c9dd81c90b623c4c4f08761039b0a4ca9341c9886a10dc21d8a612b062ac42398479256906960b989d5161208dc40681c90b26174c47e88f9120a214c47388a1126222fc7608a070b622bbc7398a0702960c6c0d58a91034a2b84a9b81cd14e20c141a983ad1c7107364e1880d046e0e5c67895831b4205f4017860d039906960d581a5101a10ac21a8437087210ec17e8a71157e0e5cac98cf12b0619543278da10dc2226c239847909024aca760c43908763b040d181a115de03e45484ec193aa08dc584880d0392164c2e98905117e23e4739c9d513862c2411b85c1189a28c4b938e9e989b103c41b80cd01b23e9a0e4c9d513862c2411b81730ba210d421b843b0a7a047c0a58a07039223f4429817d072e5ac453849c3886e10ec0ac81571e89072640682370b8210dc21c843b13862bbcafe94f30b122a44092819f042e1fbc3c1840b159e154427484e715c2268458281590e6e0b946268a3082e71bf40b989d5161208dc40681c90a5639cc5778ec10b2a174a760c8fd12623c0a0e4c1731612275437e8a070a56072474f8a311d8224dc781c3ab1b413b064068237086e10e421d890113862bbca798589024a067c10b87ef159e3b042a8815915c136864068437087636820e4c80d046e10dc21d83a9039236863ae866f0f5f1ce47a241c9926e24e448088bf1386107cafe83f1152105ce37e8fb30a5605cc74f823d0f5e36844d28f13075207226d0c43908760ffcacf85a509220ea43c187850b1227123d7c4390876280c1ff85a509221e0c3c2858915d505ce6d08fb30a56201c37e85d1087210ec3d785891e0605cc25d9629284223f447d89051262246c45f8fb714062bac1ff87b29f6f3edc4d28f1307521d727dbc3ff281e1ecc1d489c49c3310dc21d8a0d05fa28720e2ca0313b227dc4ff8f13081e1e14b8a41738dfa201c7db82370ba623f44988fbf0dfa38647db8807038a0b9c9f68173046e174c47e885320fe28b44b783ab00f2060283fc40f046e174c47e89310dfa4fb40b9934b0196033406c899d13120eac3af8e811f7b19644cc4173823e008c00a8173019250123d7c6fd0ba21e0c7de94f31e0612443d789a507fe40be25d8fb785ce3eda47fc9bf1e8627323d7c6fd0f06124440382370ba623f447f8931108a3efc1ff81cb09761ebc51682e727fa267406680f28f5f) (ReplayFast.packedGroup 6 0x238c5128553143a0564973893711d2215cacc95071432335c4b748e39d3e285c25d82e909f228a22d6c6510c0617c40288731086a10dc2ab856111c616b438188fb1d3e285c102c2051d6d23ee381880307fa586c7498a1d144a57cc97345ad945a2be455d8e930b59238e1d08a2d07323a7a328c0510ca2158452488d389da28f2328c051135a194425d88d3147905ee21b84391e86335c7cb817a91a70b9c174897309fa2932328c05116920ea44718a490ca2234a471c05116920ea440186030be21cc42a98a3d14861a044ee88e310a2215c4728937186e35ac7a18a4c91c710d421d85b70a7a154c08f88351485234ea1085972b3e291479f89dc9137548445c88bd10a624044408a0310b63cfc57c94d115d522060138435002a10ec0e0952b029e57c242dc43508763de429e8553023e2b7441ac1591c6120be30185f10bfe17e421b843b0e6e1ce44e082fd13611d6637189d1074226b2371c39f07562d22102c5f10bf219a2028c0510ac2081225fcca51f811156182834e88173d0c5564205840a2afc102840b02e710dc21c84e109f605cc56742058816081479f8051028a11545758597157612fc25d84f916023ea411f801d002a10dc1c1838d14da5c640458fb90b5b138456644bfae02209c25f445580a217c42fc84550cd216b41c183a7072a3a7c25d94272e021f9c413946109f229a22d6c435086e16b40cd8ea68b5b10d421b969888ab01442d68455047608f425d9701104e2ae47ce89828b5b0e0c1d383951d3e12eca1397010fce518452c445580a2155c5578f3f100e1cdc55885970ba623f44828931117e1d8432c8ab905d2330c25d4205881608144f584f913fe1384124cf4313dd0816205880700a2155c11885a50ba623f447c88a11262222422a83ff1d3e12eca13824907724e2c3f3882728c23a7c25f8205142e28745148a0d072a35aa102c5ad1572081452c45ad8cba13e4ade8a68897f2aec27c8b0088ab102c2d288070462174c47c888900a2155c0a285ad0eb22aec2708acd1d2628b49fb84bb0dc612fc17482e714da2c0422a905a8eb301442ab840b0b5a10d40a2843b0a7a141c2de8145087610e407c86e38c06009c74f84bb284e09241dc938b06a61f9ca3083188b5b169440382310ba623f4498843908761bf429593b90f061e1c3c2858914f22b4c575865d2a89141e1d3959e881701442ab8ad7156a2be42f885f90cd2102c57a844b89fa265454a84e3158d102e55a8435086e3a9c55a865d003a005421b84390336022c6d48ac7089249fc1d380b785da12ea028c051016e102c57a82eb132a10ae7a18eda8817014405b81a483ff10dc21d87370e723c9a0d2c4dd158e2a5427b8994816f02dc21b8439034a07fc205842b13fe335c26e89ee885703140bd440b816e06940ff801d086a005421b8b990112102c75389ea8817112c00e80150112154c05b81a503fe2e642158435086e10ec2d6814b0b6e14f4205844d046626644c189910b36584a226c435086e3a9c4de444b8aa6069405b81ff085610d421d8f7913a2280c4ce814b0466102c29e442b900a200c580440b8b5a10ac21b84390dc6086420586a509ae2b2c4df898915822ab456686a90cae01ec50c934307523a7a205c5ad0a0e102c2f4842b0dfa113422a844b1b3a3ef406687591d263a7c4df8ac10dca2ab23acca290cae285a22ac99d159a03347a7444d8b5a141c20585e908aa112c55d899d09fa2c02225c01d002a02245cc86030be217fc2fc84390e6e27044c68adb155e113422546e3848a07c2205c4090816103c74f84bb0a1228422f4c5c50b862b4a283c7830f0e1e147c595d3034e2ac44c88ae915d62984282c65711c511562d6842b048a10dc21c81f1033e08649b984d1137e0564560442b803a00540448b9908562ae42758982885710d421b843b0856113422484550922141c03d89990a0a2672283c435086e10ec4e889cd0a0b195cb09856b25b1124621b843b20d615ac8344455932213f4574444d8c0617c42ff84350bf210dc21d89c115ba263456d8ad300f6195c74a96128857180c2f885ff0bf210e4215844913822b744c68adb089701ec32b9076885710d421b843925ad07fe21b84391e8607fc21f896b130626242d685b70aa62644215898c887f3d0cb0089ef09b227aa0ffcf430c0617c42ff85f9086e10e40ff89a5137a26fc2a985ad0b6e27044e2842b889211fc2cd92d483ff03bc7a1801d085610d400a8437087210ec044855303fe3dfc4f78ac112c22ab42d6814b00f62b0c2cd907520fa41ac7f6905f0906120428385050896113401d843f270507fe21c84e513d63dd42d68ab108fe166c03c9074834b02dc00e8435002a10dc21c843b13aa2c2450385ad029616dc577853d0dfa154c55f8ae1034a2c147a19601159e2684044844900f611fc83341a58e6e10dc21c880b0cae1d6449b88e92b322b3c27e817399ae268205bc051086a10dc0e0817315fa2754584822b016e12ec1d4880f034a2c142a98abf17322b8432b8eab268506967a18acf09b22afa0bdc43917d9033e06780cd1f0105ce028817b02e612ec1ff822f0b4e10d421c8553034a07fc248868d21e202c40ec819f0346069c22a85a929e512461ff822f0b4e124422181a6892310e421d849114f2115407c8a8d0d0229fa248c3ff1012)))) (q (q (ReplayFast.packedGroup 6 0x56c22b880f0752108a22bc15b113e1cb40ac85c50a7e25fc013801d004610d421d8e9f0976104440e84570adb17242da8251277a14f43e583ad0f222a8c0df864f122a06aca5b443f80ea01440b9872d02b2092421a843b087e056c2b684bb08ae16d49de853d070659c22b6c72d086a10ec1d48e31023e14f42da845780f2265221fc07500a205cc39681590e6e10d421d840b1f32203c11a8e31023e14f42da8a95158e0b845128545084501d629f807488170e0c1d496d9097505ee0cf81ab13ca4f94acb82f12b2627820b9c1730492277439b8159045601444698a49103616d40bd8943281a1bf425d89b912e628f4407807b2ab909260b98051038a3284524824909ea25ca124cca1149210dc21c8cd709b628fa0e2c5bb086a10ec3968ebc82e705cc0e2815382a627220e2c1c5194201420e2c17300a2071418d8027086a005421d814f134a14f437e824887472e6475342499bbe271439b859d06361d6412484bb101e392a124c9bd003a17c421a85f9002a10dc173808905d219a4b0989cc838b05cc02885930b7616d44d289c92ac240ba0b9c15907461cdc02881730976203c11a8e4f034e0714a6042059032526a0e2c3a310a624c40be83410eb9069e11a880f074610d421d841f1d9a22e445e811f126224043ae86fd0a7a164c2dd85b5284227ea0d2c0891d4d05ee0138435002a10ec65085b52c3905ce18d80510c06009c0b982430b7605ec0f88e8d03ea06c418b8f1508323a7c0d282bf294105ee02881730b760c6c299817a834b509c6fc417b8c06009c40e87cb0f220c5c3f787cf1e2a106474f82bf284e35220b9c31b00a20b9c0b9812312d605ec4fd93bd05d20f1c77689fe82f7048c27f84e9049227fa0b9c2e702b60c6c00a8027029e05641d185c5086a10ec0be885110a6215c47288fd126e54dc0bd81732dd219bc2c986fd0a7905ce173815b02e63e244ca80cf29b6067c0d1863082f70944a05417385ce056c20c8e9f003a10d42fc8015086e10ec4ec89fb12d6103c2d585b5277a0334174808913d627dc29e938729b627fc2b7961282b708ac119896a80a3180c2f880510e62056c5848a51034a27544e183a3038a106474f8a31081e05cc57085c5081608140d38afd0b6e16a45038aef024605ec0d18bad159d081602886030be21cc40ad8b09034a0714205859314a227540b98ae10b8a081420c8e9f1462103c1d189c3101a08dc2e988fd11f2214c4738c4d02fa54dc0918a071e7e2bbc17485732e2a2c12205ca5113aa05cc57084191d3e009c21a8015087614f40a782e9081505ce2a9817288172c144058f3f15de0e8c205892d1ad62afa205ca31160a1aa440585c3040a103c21a843911ca242ca9b85710ada4ba4950833f0f264e8c8e84205886e10ec39b87ae838b056c0288a51161206944ea83a31386180c2f88731086a10ec25d880f110208d450381c51cf614f20e2c2350746270c2c985b715fa4decb7488fd10a624c40be83411b41069e11b822b15fa16dc50341a582b615840b9cafd02e62afa0adc0510ca216b40ad85570ac2069430185f10e62069c38181a9038a13a427f84fb0393102c55c41c5886a10dc1028982835310dc21c8cd72c35069e32885ad02b6155c2b08125034b103c57c8ad703fe200c2e281a7034a24b41d09442834f2be421b86a70d5e2bd45638fb9132a599472641a5887210ec48595550f0a3e120adc5ad081e194402886030be217fc2fc875902b627444178803288624b40d289c90aa627042e281a9121655540d341a98d521abc47f41a5905e510c4968803081e10dc21c85c12b72269479f89c50f0a242c35286af1f45056e02886510eb2180c2f88731086a10dc21d87d90d1e12ec42d88030e06069411b815b1e7e06a429e811f1f5e24ac2cb85d325ba4b3447e8853126205fc3af845712a906a617482370e06200c21b843b0b26174c47e8931288a19bc17381a903920bf427f8a6882b7200c0138435002a10ec0a78f130a7a510c2c9815a834b19442d687d90d1e12ec42d880300a21d6416186030be21cc40138435002a10ec0d2814f1e2627ec29e94430aa616a47ba8937125a17a44f988e910ae07140ac817b2b3210fca838b26834b194434784bb10b61c0c02886030be21cc447181a5113608cc1748f3f087210ec1738b991306264432b92ec91c70ba400e8435002a10dc1738b99157202244cc807b28a1226e34784bb0ca2216c381880300a21d6430185f10e62226c0d2c5b70349226e21a843b0a7a047c4a181ff1e56233a42dc2e916020b9c55d84fd13391a3e3ec80510ca21d6430185f10e620ff4a9088b910a61a3c42d8a028fb3180c2f880510e6219443ec8015004e07040a7812308021c0c8a347d9803a17c421a85f9002a10dc55d8669011a3a9a0d3c785034d16b632885ad0fb24c1474f89a9074628b23ecc5ad0ca2180c2f880510e621f644e88a2d1d3e202444d485b9e7e216c5758af90b2e4dea3ecc5ad0ca2180c2f880510e6210e4401870311c60ff447d8e930fb21cdcb3292e72bb6259c49c88bf2bd223044d289c9018a10fc5f647d98c0617c42ff85f90d1e27042a9961a8d1f0ff43818803086a10ecaed8881046a1f64789868f1e7e164c29e811f0b363eba47dc8031352576c39b87391c31238e74f89a90e06200c21b8439142e) (q (ReplayFast.packedGroup 6 0x1d9c3b887fe892307ac22bc0a528d9113669f8c2b0b3e34ca225c10b1c465182224c809194a107221fc03f058110ee00a87950f325d0a21cc97900fa29da21bc69f0db510d64cf807d157910ae1fc8c828817482424c90b6874708c4117822d16d10e5e13182610f360fb2176c22f045a25f2172c5a50f6908160e58d0e838b05b43a89528834b187c351415b82b64134239929882b711b4235905481b318642204023877e3c5200ac0d902b60054011855f0895056e06c84f900290366011855f156a00547ce815a819711cc938401d8482591a00ac0cb034a0e5c00e8205002a0bb406c840b086e3ee4b0d8023003a00542b2808d074503660e28023086e29644c18fb905ca2ab450b80d90d5e09a4166888b1112228445a953b12062abc2ac8ab485db12ec21582ed130510ae25d8e9f003a17e41428023086a005421b82ed12ee022c4b7843904d21dfc80c901f08d6405a065c1a513322ae421580230196159457a442b957206944cc820514d20e5c0e28023139a055c21584bb019608d457a81810ab22a544288adb159623949f5442b834a0b9c4cc41a5885603bc011815b034910ae1cb8015003a03bc205c08b074707140118435086e3a9c3bf842a872f008c2b1839708160bac1d1440b872e3d44011877f086a10dc7554397881610fc4de420580460e5c00a83b1076a12ec102843708760bf40e2801d011a1ddc3bf8449046a115c56d8a4d1572056403f8181089a4fe222bc015003a023421a843708ae3a9c51e445785d612ec11a81c5086a10dc22b88b910a6102c0c0817f02b22abcac5834328a1115e25d8235038a4ddc20d845700fe113222bc1a50045113621a84372b160cfca284449872e008c00a8205003a02343bf844c872f08141cb83a3939a071400e85f1086a17e400a843715720234333807f049240fa1cbc20505d6008c1cb8173284e3a4c9f683a3087201fc21fc07d12cd10e60e28435086e10ae81f846920810e8e1d189bc872f4fb421b843b05fa071430185f10bfe17e410f8e81074627044b389bf137a01f41cb43a38746102e03f807913050e8e0e28435086e10e481f9041208611a425e8aac819710dc21c80ca872f11248204249a08211ac82341c988da11e493f41c58046158c124801d0be210d42fc8015086e02340e286671d4d07160e481c5139209247a184e1137d032e66b80ca849307244de82058ac6008a0e4c1c90706092420c820484930e9425d4205804612ec0ffc823049a4e2a0e4c1c9284e007400a817101120e0c2f885f9074a12ec17486671fe907261d28e9e838b157c01141a98fe21f2a0d3c479248506962af8ab482f7208c49341738e8e0dfa0a9c79127fd04963f787ca820b37b4951929b09364aaa067c659290d02de405850480a308d4b484027a0be41ac23590828047008c05b899d004e2b347a18b0109fa2aea013c023016e267401384e915f1009e01180b7133a009c4e8805112fe2bac00e8015086e10e42da855315ba2aec044807b0892124483340b78046033c05b8af8819f52e402840b7804610dc21c8cd70209009e0118561024a2be2011c0b7086e008c21c843b10ca586a011c023019e2b6c05b84f3004d033e05b802700463d0c26d8ac0816f008c028897f0c0600742f885ff086a17e400a84390ac216d42a98ad3155e270405b95ff1e8626340448ac100f611fc83a905d09661a7c83c40b7804601442b08553155e2e64a05801d086a005421b824f0349009e0118051086e10ec0ff8ad705fa155c53289c9072e033c05b8f1b15ea1a9c01389fb02a6215c49b86590ec1054e2ab89c9045610dc21d82fd14ca055c21a818100e20e8c55a402794ca25fc57285c31f1207fc3018027038a292418a950d150a1e241798913114a564a05bc153046a02da0a9c4391b522b1c1cb815712fe2b942e18f8902a60b9451280d9106e068c0d589fb15322a120a9c1ff10a222d40be8153150a05cc4fd81c505da292425d83ef034d05ce17684bb07e258ea0a9c79102a627ec0918a490e5a4ffa0a9c5bb0409033e2ab89c9086e10ec17e8a65072e055c4bf8ae5132a08cc067885120da2ad2067c995019e170c7c4889f106e115c78e81ab05e254345424023804615840b98153132a15842158af509fa2ad20b9c4ed02a6056e4c184e909fe07220a9c0230ac206a2065c4e109f22b2a011c02302a6008c02889bd297213c44b3407590365032011c24900a225fc21a843b02b205cc396802313ee08ac03a885111f2032c29e811f075605f2065c97f0b2616d4b748ae480eb01444bf8249004627dc115817302b2171444f88e500ea032c5618e931442103c41b819f03422a04acb93e514c20bc41cb8f1c819705644bf9591156101d6ac7805112fe008c0658437087213042688ac2804701440b9872d02b2092439b85c5086e10e403a843f0816056c0118409101e0ea4a9281811b6a2144429889f08ae206c2da96630f961e0c3c8890d02f620dc06584c709ae29ec1f889ee82f7068c0bd402382b6056425d802310a221040c08383277a27ec4ca80cf016a03ca011c4bb103a104474f815b0e5a05642e2853f12fe009c00e8023086a10ec44f856d08af27ec7c489950346033c41b440b887e01442058f9902b23d5221fc07502e60924028843f10a2214c45c845708163e644078e5088af) (ReplayFast.packedGroup 6 0x4c54b3e40778042284c1318261282e01dc507409b944e0084509826304c208345c98a0f06f6288c04d807787de01da04dc0770136275c12083448137098c130820d1726283c04d89a7048e0d1627f896c81371bf40108a1304c6097c1cd809b118222e4429889d106a0d1450d8d8d14150dee010824f05dd026e09180778e5a2822010c02105d20e22010c2e70c620dec50583bf00ee0084507826324ae0bcc504809b0be10e265138389145e0dec505872d0e3e17fc504438b810e5aea1c4c66f06f6282c1df80770042283c3c3838913ae090c1748a27100a1a443d88945127e2274453838b14120bcc1a294fd07b2047c50f819f0b6207c21c5c3bf0712275c1748a27100a01dc0108a0f0f0e1a443d889450c62269c173896d046619bc1bd8a0b2e6605f451543898042283c3c3866f0c620efc03b801b0be6097c2fd80130716246c17382e9144e021c9e896bb07121992337c37b141618c41c989a6871724bc1bd8a0b0c62269c1df80770036097c009866f071628241dd8a2b05ce200ca9680870c9a5aea1c5c631134e08ac1bd8a0b0042283c1c594dd071228aa337c631134e0efc00d801305ce25b404380792079194613185f30bf6494c92a86d50cc90dee318825f06f60ed41df801b0be617ec00982e7010e19a4b5d437b84c6097c1bd83790fce193e107938a8c63098c12f86311c3a282a318cd5f0c6228ac1df839505d2289c3ed865924d518c61dc8a090bfe0ba451345ff8042283c51582f3077e098c36186590fb6494a1dfc021141e098c2ff863114120fd44eb82e9144e0efc4d38d5f076628ac3ed8a0b0cb20bcc8c9833d027e44a21dfc2e9144e0b9c4b685ff070601dc131825f046601e41df8a0b1b1a0ed450d8a2b0e6e0564405955c877f008450786311412006c00982e702e2021c4b680790bfe01dc131825f06b60bcc1e3903b077e40443ba828d207118c62ff83b9134e0eec5158021141e098c00d826100260b9c174896d010e289c3ed80790cb2180e81883cf207117fe0108a0f04c617fc5048351069e1cb451783f90c0517fe0108a0f07ea0fdc4eb8f15145d01de13186fd00ee4c2c136c351141101de1c180770dfa098c2ff8a0906ae0eec1dc83ad023e09b450546038296275a136c9a702ae28ac0108a0f003617cc2fd826100260b9c4b6808700f205e4428889f2b26549c1e78ff7051a09b48184179846601e40bc45ff80ee1bf40108a0f04c60fd4720833f0652275c173813f077f25b4131801b0026269c04380791ff101de0108a0f04c6006c00985ff141201dc517870314560b9c4b68603076a0efc50589a7010e0bcc03c90348c0717fc50486fd04c64c2a03bc2e700ee275c78a85ff1412098c00d825f0026180c1968d7923de0a2c79690348c0725b40108a0f04c6006c009918f05e6282c1d989a7010e01e47fe45ff80ee275c37e85f984c6081e0a5835680ef081c03b82e70be3006c2f9825f0bf6004c04396bb04db0ba4332407780ee28bcb7c8077145e3ec450482070042283c131825f0766282c179826d05d235e43ed85e983225aea136c263231d081e37e8263013628241038343065e048c19d918d077e269a103c55f1446168c2af8a2304621bf404d8021141e06840eb856310b2229c42e88a11412008450781a10382009400989a7029e081c1c183b51416055c1798ce506cd026e13185e880ef070437e8263004a004c03b809b134e09b40a785e987760d421c4c5a505ef157c511426d83821bf40108a0f040e0eec2f4420784c6097c7af8355141628241c482f30246449204dc56300ef1bf41318a2b0e06282403b89a7028a0ee41aa40778b4e28ac1d5822b10060084507826306a20d5c1d6811f1416081c0be885c80432574131825f04c20e5c7ac8a1f13ae170c0d180210b5a28bc1f283e70b3e1e1410682170fde1f941c0938b14160e0c1dd83b9081a28ac4d388030e7208ac0ab82f70dfa1bfc3808357023e17c40eb885d10b2214c45088ed106e242c0bc95932a4e24cc9dd809b0cee01dc086826c8be30084131826107ca08341f387e5271616b451782f70772097c1dd801b00261ea417382e9010e1f6c3eb95d685ef098c1308f5913ae00841f2820d07ce1f949c583b9134e097c2d68a2f077628ac1cb8a1f0b3e006c00982e705d225b40438a270fb601e432c901d043b14ac845402184c609847ac89d70c0a17cc504941707ca0f9c517820d043208743f28401271617a417b84830e6200841df8123134d120e1318d77235d008613182611eb2505c1f2820d043208741f387e527160bdc51785e904be085c3f783811416275c5048401072e287c2cf802085ef28bc2f489d71412100420886050be6097c00993cd0322357c39882f5a42246bc1459058804328244ae82630042097c8a09147224e442488c8d850a6a0bdc17a913d22721204241803d0c3a09b22f4c9d714121004131802500261c0c51583bf134e053c0918d7922110e5e0de83968b5b098c13094168ae7204c05882e113ae283c2b983f103423e6c2c980750b4e28ba2d5c81b0bb115ce51189d7141e168cb4e4571848a4f4a2b7c3ad124d15b600a8d07279114163f787e71e460fa20bec73902ae214c450893102fa564c3ae811f2a61131e15f94b129421f3c1c0872d0a8513062a4810a897b00ec30c933a8977))) (q (ReplayFast.packedGroup 6 0xe7c04d90131ebe09a4533409b9496272c2fd85f30cca00842078263004a004c9c383b503f2299c08f814f02ae542c04d81ab150d05f6403826304be098432b8ff502fa292c1fb8401150e3d644fe417d870616b431883ad15fe272c533817d2bb91dc60eb84f30d4d1d9e12194a68ebf1a343aec0b105810a8617481d70d4e006c00980871abe18c42b987db0be6181439882630eb64c2c1508191160e3ad4581475b8eb625c2150c02104c6097c98581911c8257d43818d79054229aa3adc4ff14951bfe1da8f5e8ae7098c12f8e1c886b097c13091df05164612150c26922e9075e0eb82e916064ef4010826304be0dec2b98657157a10d432d901f201240e4134832514de375452741d785d2075c2f985fb06f60d1432b41d78abe0a8437f863103ae260403c89ba8dff0a8430285f30e621d6c03e80791476098c72089bb032a4ef236ec6a305810a8617493bd0706008430282630be6098437f94b31abe18c43ed87310eb6033415083f7080239040c886dd1eb21aba150c0211692292c519865904d2416ca1982a08dff157c37f475b84c609844b883f7080225e47ac89688dff006c009808705d20084131825f0fb61d6c37f899713361964804901f207209a419289751baa25c23adc02104c6097c4e589cf0cb2402480f903904d20c944d78dd513551bfe17487db0036004c04393bd0c0a098c01285f304be17ec37f83c70e6236343ad8e4107ee053c2db809b14ee1194298901d0f5651423adca4b1692201432c8bfd14811bfe1748dd50dfe1d662f9860104c21a8c380d64b05811abe010825f13fa280435789de8dff0084131825f04c2026c36e84f714ce09a480883cf201d180e13182610c051b76010825f150e2a2c52986af8cb257b2353cafb13261a9c37f8a470c62271c03c82e915f61a9c37f8a470b5a2bdc4c9801b00262bcc40286af010e271c11987db0db91bfe131826107ee10045418f5913f11b7612f8ff50706008413186592686407c56a82691b1a298a357caf315f6181413185f31abe18c457b87db0e62291c32c87031c824c340c8908a8d4f264c00d825f00260ba457986af0d1e40540438d5f15ee1f6c32c920c8d1f264c357802104c6006c12f801304d21a9c531868f1ff91abe2f985fb00e201e432b89c71abe1992353c02104c6006c12f801304d20a241458a630cee1a3e70e80868cef17cc2fd8657207a0ed4332466f871a5044531465784be5aea318c2631ee516b613183bb0b5917fea088f5f139d17e61c68a328be30ef455245d3803617cc12f85fb00265ccc1dc866507150bde70b844305ed16e626d8af28b5b1c9c1a845738efe1f6a2aec9f907e22a0a25fc97d12f20fc44b4441f827a0d3a1ecd205251e0a348d04207ad0224846cc41d780fa01fc4b2402180420b8c17081d7040e37ea1dfcf2f1f8e3f121c4c55f027e0f2a1bdc01b0026022a1aac5f30bf60d162af866485ef263c1cb8978840f137427b898683af03ac35f875a80ef0a3486e402183ae275c0108a1305ee28bc1ff80770036097c00982eb040e235c36a808b2d75081e0eb820700ed0bde03b81d704c209b634f82c1040f0bacb2541d780ee0bac4b68c8f09ea288a03bc263144e01dc0eb85ad141e0bdc4eb826d068a0d541038a0886ab008450983ef06aa16e42798a2286ab098c95691a9065a4942136c26304d90d1603b81d705ee275c2c98a270c0a00942f98013068a288c40d83550aa6508c08f844529ed0d1617b89d70b26289c2ca8a1f036604841a243558042284c2af85610aa628ac4d38a151436195c36e42f783ae16b450780770042284c513881304c608bc1aa83f106ae0d4408f838305ed0d560108a13045e289c4098a0907f60e2420f88bd12020d5409189a70ac2288c2e98a0906aa048c4d3856106f50d560eb85ad06aa283a1bdc5a314450d560108a1314120fec1178a2710260e2417bc41f117a217ca0f859303ae01dc51384f30b3a288c50f881b0f1e1f2a0ebc0770042284c51782f713ae08bc1ff835514120dec45e88b510be229c0eb8a1f072e283c81983bf070b047c197848283af0084509822f06f622dc48d88bd10be22e4450838907fe097c0d1859f0f0a0e149ea8f7103ae28ac4d3832f1ada157450594ef14350d56517802114260bdc4eb83ff045e01dc1318355281e22f442f8357023e0efc5078397143e167c7b243bf8042284c2d3941e86ab01dc0108a1304c6097c1c18355028a269c1d4838f077e28aa17bc07704c60bdc136c38304da0e26010839914250bde5138a2f05ee28240108a130136283c1f98d990d22026c50787870042284c1f98813116e246c3d887b50e0628ac2af85a114450bde2fc80778042284c03b8a2f05ee0ffc1f989d70136283a17bca2700ee0bdc51786fd0042284c409838913ae026c50786910f0e1ec44a588bf1b32098c1c1814b069d0efe7af8a0a871301dc51786fd0042284c1df8a1f07120e121dfc0211426289c03b8a2f0dfa204c1cb8a0f0f0e169c25f4389929622fc7e042f78c0a17cc39884f305ed0e162cf87b286f7008450983fd04c6097c49e952107060e144d394111415026e13182611eb101de03b8a2701360084509826304c2505c1bd857305821f143df84f30bb2288a03bc07706f70084177407780ee180413080c505821f14a0481210a76) (q (ReplayFast.packedGroup 6 0x34642f809b000607047cf800703b2034454f817d2571034642f826304c23f0445b891b01a22a0c2d292b9110e02c408f82c10d1a1cec37e8357146a35e41c2918e83b3026c00181c11f3e0764137c5f304be17ec13087590fae0b0407d83452d75076604d81c11f3e0bac04a417d8136098405886a7058103462d38fc1116e246c40481a104c2385c3af8f9a800f026c00181c11f3e2a3c00381c101a20bac0d0809b155217cc30082611606204c7cd80b10db90346010809b05860bbc04ac25f06f65aec13086d50e01001e131825f000e29bc6c68adf0136168c57d8aa90abe158455e8b070dca274a003c09b155208bc0108269071a106c45c88a12a762b7c2d1855315f5000e04d802104c609841cb83e707ca05f43c187e5033e08340d88003155229bc5768a05071a08bc1348007012a03442bb409591e223d445088bf2a764ddc2118adf15f6203c2ac8b06800f0084001817d14de09a404d8aa9071a098c13083e5036228141cb8aed041a067c1f387e5000e0b04058809507f6034424b82ec81a3164c2cc85d915f50256117825f0836483c45e885f09420762003c00302fa29bc131826107ca06c4502802104d2097c15f800701a242da003c00302fa29bc131826107ca06c450282bf004209a412f800701a242c2003c00301362aa4131826107ca06c450283fb149e05f453782bf004209a41c6825f0cf20274003809501a242cc85a90c104e20d3484840d18be6180435182eb016a267a04ac25f213a45cc8c081cb069a440a003c3cd04fa21fc4358883112e000c04d8aa904c609841f281b1140a0fec527817d14de0afc010826904be1bf41ab8007213a074429685e8800f098c12f891f000e00dc859400384c609841f281b102fa026c01082a1089209a406889e7071a025400182bf04c609841f387f107ca06c404d89e7101211f41fe89db072e0864157826f0b7a008429b8423116a22249e588d113d914de11a856113450abe4fa8605004a097c3d686310ad6145c914426f84c6097c13091f523ca45ec90082ed0cea02743d48271245e0d3488e400387fa00841cb8269057e040c1e6826304be0984912917923c647cc3d687a90c2e19d491192270006148c91040958136098c13083e503620a840be844901a2279c1c68021072e09a40cf83e70f060f34160810313ce0ff44ed826304be098404a909d216642c485d8677216a19e404e888310fe09c444b886b21220d348608007123d02564f383fd004227d4131825f04c214dc2ba8037055e478c8f9809526361774355826f017215e44a7889111e90abe12f826104fa0abc24f91e08aeb097c130916f04fa45e229bc2af10fe21ac2f9860104be14dc7888ef7242e1b54351453784be45e424f9176855f17cc009844481a3008404d826304c20f940d882a102fa11241348397079a097c1ff8401153a167c068857505820abc08185370d4e427229bc40104c6097c13086e7216642c485d86770cf2027443f827110d64244788853721711b9e1ff86a78be6180435180b505d625f233bc25f04c242c413e90ba855f005413083ff072e2a742cf84010042098c1f281b102fa112413483cd0c0a17cc300825f0bf6479485e93f30bd221ac43f82af11be488a2f4c25f22f642f401b8f11123e485429d922e8aeb0afc176c397079a098c12f826122fe47e48f4922d0206489433c809d04fa09c443f912110d614dc788921881a30e5c04d83ff153a167c200817d04c609841f281b108921ea42ba80d105da0bac3488aa08aeb0e5c12f826123ca47ac29a810323c212748f140d1872e097c068917b230214d48bb8103093a45e2081c0150c0a17cc30085fb11bd034600a867504c21a3416080b1072e0f3430282630be6180412f85fb0c2e03448fa91fb0a6a47c4788886b10fe09f446f91f281a30e5c04d8a9d0b86098c13083e5033e0f9c3c183cd0042000c2ba88f510c207541388039020e03441328d0b0205000e373800304dd112652b83ff13bd0a8604d8021089209a4150444984c609841f281b107ce1e0c0be839714ae297c22489de8543097c8ba826323de05f404d82a106360e1c196832b23fa484488c83c107861dd42f44449845e167c674875f29110a8604d839704c609841f3878307ca06c412f819f0542279c4ed89f510120e3420e88b9117a22dc45088b3123654ec4f88631241611243da944b0dfa12741ab8537240d18c62cb855313f10a8600a825f04c2098c1f2821907ce1fc43c18397013618142f986010bf60a843188677153a237c904847f11a22a5a33bc22f291118c6131826107ca08341f387e5072e164c2d2859f0bb22b8a150c5a701360e5c131826107ca1a3416080b1033e0a8454e88092e450a8604d826304c20f9434682c1016233a415080b1033e20f40ec8a9f045615844db42a1816233a4130826307ca08641f387f10042216444488ed279624cc54b847d11a1026e173809a83f30bcc8f741d784c6097c37f417d84c6097c13083e707ca1fbcaca409b83ae1a9c174809b133e13fc581409b85420ba40eb86a704be1dc44cb823b01362b9c1cb8a8703f21f6c32b817d0f5a0fe42c995d713fa0afc3b341f984c6357c2d689cb149601e41cf83f7206a19dc1798a66813708ec01080cd0b82098c2f9825f0bf6165c0be86651abe16b44e58a4b00f2) (ReplayFast.packedGroup 6 0x25d427f8a668207035413182610006505c081826d058a29cc17382e908910b16010826904c60984001941704e2098c1308003282e00841758979019a0bea136c26304c2000ca0b80210d5209b4543410381aa0a9c2e082a100060084207826304be098417c91ef07aa0bcc08186a9058a0d84a2388bd0416055c1af91fd04da097c52589cb077a1f6c57f920d0cba2ada1b0c0030036004c1b08aa114960b9c2d68fb108390d86001869f0ae9040e131825f05f247bc17982a107ae0f5401080d5054e170420786310c6e0b34447836104162034081815706be0ba44db91fd0be228da1b0c88f111a082c1b087e28c6f03540018021019a18dc34f838509e6265a1c2c2e7070918de06a857584c20b04b2582e70ae918c6131825f05f247bc17982a107ae0f5401080d50b82103c1308815288e0bec45a80cd12161ccc31882c1241e02c4b2582eb095a13cc7cd89fc8c63000c34f835504be3abc0fb80030b4613cc905899714960a0c71f42fba88e4e6416642f984d20082153c23d047608c44f382e712d1040e40a880d10222a8457f85ad1495035629b8a630542008413182610006505c54182a5020618c415389630f3e097c15f826923de45d490782fb05f20bcc06a901501f6592a06ac617004209a412a829900620994435886d105a21a448b80d500a61ab439e869520b6224431b46318042097c13490b68207000c010825f016209a4257840b241616bc08145378a6e18c44c982eb0e9118c629b8261000603bcb2582c10d3e13dc57945e994e606844f3457585d60e1229bc5370006008416182610aea177616482ee8af3000c01082c304c6097c2fd859329421f3c1c095e102c615de3968e048aeb14dc175838527ee168c1aa45378036004c2b981d705ce0ba420ec0870fb6195a0bec00304c605f2150c2a105d20a8413182610006505c00d801305ce107454189f915e614dc1fa8a471f6216b4043843515ee1f6c32c90308a6f097c130868f23bd1076150826304c2000ca0b82e7083a112654384ff12f11076001802104c6006c12f8261002610740438d5f1f6215cc3ed875b089209a417991da88930984535843914ce196491d441d804217cc12f85fb04c2107421a900f1fee40a4134828d0512180c8138665076a16b421c44358042098c2f9825f0bf6098421a918b0cca16b40eb843904d2476c179897100f226aa21cc9df07ea28ca20ec00304be09846af8fb10ae61f6c3ad918b0cae0fd435742a185422a7c172838589e62a821a2c2610592000a150c2a104c609840019417068a0fc44fc838505d612fc27d89e8872f22ec211438585420d141f889f906ab13cc4fe434584c24614131923504be477c01082c30be617ec17282ef086a0a241469029246e48ec07d8665270e430c3aa923d006e0cb4ab742e584c209b400142c98d3e1c02150c26304c2000ca0b8a8304c609840019417054229cc01082c305de098c1308003282e00844bc80cd13c608c434f82c101620b94164826914a60bb445e884701e610d403c828b051e0fec4d99183075e28d2176c26304be4ddc66183831ebe2a2a172c02112f203344478847087203ca150c26304c2000ca0b82eb04e313cc543426f8b5a19920ecc32b224505f63968350813717142e18ad0800f04fca044003800e000c04d82eb03b1026e04d899f09e22af204dc09b02fa09bc1f9897d09e22a4a137c97909e229da0bec02105860bbc03bc47d04be126424b849300ee0afc8d6920f02fa4a6c1468f29255d01de13082c10daa01da0ecc09b00420b0c17782610be6180435182c1018a3e7c07d849702fb0d1482b409582fa2a0a03bc25f081601dc85040078006001c04a809b1f3e076401082c3191e0bba0ecc5f30c02098406282eb0db9025604a85f30c02098417582a105d609ba068c2eb06a9025604d802105860bbc04a801506f618142f9860104be17ec77788df2412469c1459050800f000c00381d901a22bec1f98a8281a3076417282eb04e20fcc06842e58136008416182ef01363e7c2f9860104c20a8606286dc83b3026c7cf85f30c02098454f82ed05820b941504007800e000c04d81d91552279c5398a9f0b42026c55488070f0e0084161825f04c20bb4160868d2a9a25244599463153a06cc2d8920b2352048414682ef0daa4aa2176c0c5054313d44be41d9800e07645028afb054208f40108261058209c458186a905d909c6175827085db1a342f9825f16065624a249209051a469a150c0c504e313d44cf41d9800e202413888bd116e211c48d81d9054202c417680c50b420afc0108993019a08e407984ad068b097ca5e42f7847e5c42150c007101209c445b891b03b20a84176c5a113f10a8613082c1101209c445b891b03b2164c2f9860105420b9617586a2855f0e941cc838d0bf204f44d742a183ea0984160809b00420b0c00d825f00260bbc36a96bb027e021a138c26304be108420e9447046a0e0c33789c683b32024003800304c207643da868d05824fdc4fc80c511b905f60be89e283b309843c38a8313c605f4160868d047a20243eb84f505d60bda0bec0c501a313d44bc40078006026c0e08f9f000e076406881a114e6531454140d18136000c0e08f9f000e076406888bd12923f0454f817d100e08c42d2939482fb09845398a9f0f0e201c95c875f05c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9b600a81c703b2000c06a881901a2008430285f30c0217ec4be869f270a237c4c7826d04d225d413782a11942264a150c5951f5109be131825f07060e94a08896484db098c12f826d079e47e424b91f284db097c13091e3092e47a20ecc0d5012b03440e0826304c2000ca0b869f0582328404a41c785d203520bec07901e5035606a826304c2000ca0b814f92f213dc54340d580060344162881d0486331400d801301aa5c042b785ad010e1f6c0a7817d12ea26bc1368a6a82fb0084354840f04d213dc4c789651336170c3c494f8829f006c00980870042103c4cb8ae71396299c57f80cd0b8606ac1198d65079e0a8206ac00301a20b1478a8383103a090c6628021081e098c12f80d5029e265c57380cd0b8606ac0be8a671b1a15cc56c89cb02b208cc03c94ea82fb0084131801b04be17ec00982f304d245c419f833d23f6445c9c391f705323cb4808414f858a000c0688f15103a090c66280d50042098c00d825f0bf6004c27b898f0f12040c4ba82f304d245c419f91fb270e47dc32c8299133640446af808682070344001881d048633144c785c300421aa478a8383081e098c12f8d8d1716262c4cd87371016196445740d592e213dc52540d1829e03540688345020627f427b8968829f071c0a7825f02fa5aea0a7c1c704c6097c0a781d9231e47bc1469252829f071c06a814f04be4464884828d22850766081826304be276c1308003282e278c17989df1b1a27c42e281c701aa053c0ec83d704de0b9c4f3802105d627f440986a9081e0c846cc88b512161cccb5d838102c656720ecc26304c248d40ec918484df071c12f837b2d75071e13182610006505c08189e301aa071c0a789db07de39044f382e7277a0ba41bd896913fa15843bb89a304da28020e3c0d5038e098c1308003282e040c4f182eb13fa05f42b089a313d2196c03f860282fb05f40cd959c838f008416181c7068a0bba0e3c10312d2098c1308003282e278c06a802104be37547d8837b13be0a9c4d1410381aa098c1308003282e008412f8103059225e4172899704de071c1bd865707ea25c46ea85ad12ea266c13486591bce479a0e3c2c9038d053e01280130ac2053a137c2c9020603540018263004a17ec00982ed04de25c42b08965029e048c8939109065a4e24241426f80420b2416182ef0be617ec13742ed8592040c13182610006505c4bc85f30bf612fc1fa826f12e10b2606a80030b6a093c2d580028207035416493bd020603bc2fd82e905da0decb71865685db098438042c981de0d14176424b84961762162c02105860bba0ebc81b2925040e077826100060b2408182ec838f000c01082c304c21772081c021019a03549de838302060ba40e383f51496075c21c826920b6222c450953b1482156c010826901de006c009808713560a841e7836283af292c077801b002615cc0eb808713561f6c5a4826d80f209b20e3c00304c60984a0b810305d203549de8383045a0084066802504be004c51a8a87038e294c6c6857303ae29f40a789b315161cdc0ac8e410246202c37e88ce838f000c1318261282e0ba454380d5277a0e0c010826920b6222c450953b0aa629f2081c0d5277a0e0c1168021019a03bc13182610006505c207801b04be004c6ea85ad1f62021c0818a53151626cc39c826900f2055c1b48da71146211c10581c701e5040e077801b002603540018fb1010e16b46ea822d0042098c12f81a1020629ac4e782a784d201e415083cf2021040e077801b002603540018fb1010e16b46ea8103135e0ba403c8a670fb609b632c8602820703bc0018fb10b5a040c1e7826c8543008412f826104d201e4807426d8036004c0018fb1010e008412f826105d210d4134900e82070084131825f02060ba413487db139619648fb41038042033420780011ac9035613182610006505c010840f04be0a8406a810304da0b9c1538a8313f2264c1e983cf045a0fd413480cd148e3a942d68fb115ee35944e342a789e60a9c2e0826d05ce0b9408180d50542098c1308003282e00842078a8713fa265c1e983cf07ea033452585ad1f622bfc6b289ca84db0b941368271954213cc54f426d84c60984001941701aa1574172826d04c60984001941701aa157417283548207035413182610006505c010840f04be040c162827105d21a7c1758a5713ce29cc2f4897d1b1a0fd40668a9b146e15e417c83af076226dc55281591d310be600182632c0a0d3c1a8853929410b1608180d504c609840019417150627e45318a9f07ea0be452342718206035413182610006505c13882c5150e299c55083f514960be61d6817c858b040c06a826304c2000ca0b82c505da0e1425f42ed80420b0c6ae42c5820609c406a826304c2000ca0b82e7058a13fc4ba42c58036097c009857303ae021c3ed84ff12f20fd47fa83ad12e109c6131825f13ce277c4fe857303ae0b9c6c68811134628044b48edf13e1040e06a826304c2000ca0b855d02060d5413182610006505c06a855d020609b61f882708207000c34f841904c6097c08189df0af23ea41c183a71ebe2802081c26100061a7c06a8263282e10641f88a530af23e5417640d584c6098400194170a6e03540818a5313be09b452b8815058a206434f82c101625a742c985990f9a1e3c52f42c589e6299a136c2e705d2) (ReplayFast.packedGroup 6 0x124c33785910a520afc7ae475b859e0b02389c5ef0cc9088611082151b621c4c08f819d0cde1644295875a8ebf1ceca4046f58c321bd23adcf210e7619bc2c887eb0b9217343fb85190a5a159c7878e370a521d543c086df1e0a17549b0846d1e111d665b18b2116f91d26a2d82e3280d1d0633785290b211cf62948e768e771bfc39d8e9d1e760cf43808e5e8e7719bc2c8873b1ce20d0c2968e3c8e770cfc1a087338e0238a2389c7011c6d1c4600694ec8e1737747b1846d1ef51c06337852d0b211bfe337852b0b211bd619794348ddb0bac04746e7873e0e645e846dd8c7e199a357c5f528bd1ab63bf8d828d4f1b7c37086a71d111aae2e685cb1de2365c7be46a79c8e39aa347cb311656165c596464f8c9e30c233cd569078517fe11a85fe8cef06543bf83ca8cdf19bc24a86768cdf221433746778cee12bc15f8e088cef12b424a8f8c8cdf172c2e7939f095a12bc70f465786fe0e041d783168ca315fc70642af9b5e0aba327d6351831113e2278ba707e62ea2282c3ad0a0a58241be87e50c9d18de36b870a8c631c9438a835e8c0f1b8430987a90cea1c34491887f112636f2302c66d063110be3108775085d04b609683808c0711947534601868644922ffc1591d9917e605a8f908be301ac76a45e9837a1e6cae845dd87ae07ba2edcaab091e1a1c3e645d3847e4fc40f645c5862e4c2a2e1c053270517068d7832f231d0d8e45083628b7303a401445b38b463ea21b2c73906c916b606093808b5716c40d982f68afb52c498097448af30b8c77445758bf618fc31e806f005115ce3fa87e90f0115be320971e802b0054388455d802a28e20fec01503f9156e00a88de8a17005428541b7802a06da17fc01505fd14e600a94aa8a6f0054b834501802a341a25fc0150e81120e00a947888930054ba14439802a38ca21bc0152da5060e00a8182886b00546df441f802a3a8220ec0152a81102e00a952e8267005409943d7802a532a1eac01528e50f4e00a941287a300543e843cf802a25021c5c01527650e1600a939286f700549944361802a4c9a0b3c01502cd00a600a802886bf005430343558dea15f428b4345807255c217dc819086d0be675d900885db098c12f83b11ebd0b962af83ca8593155c3a942c5a3165afc7fb42af83ee3a3c1488e6c854f42d414690d0854b086c7b0414f8462053a138c419182d09be4058d6a84db1e3c6404037806e5b0a06ac80f01a909ae1d88e5684c303a46b042558c3a20fa103c3b31b1507e611e85da83bb029428041d982ca1c4a0e3c8152de9070608986ec8043005416180212851002e2e1800a82bb1034a16415187f255ea0a7c807299104366a7930282075aac22940d58752393a068c23503b902561d4948c810f1004aef40778752549201bc295240500961f78c22803706b4b224013901e1d8a001c00301a216ec00a80130006034430285fb0be6180440c869f270a237c0438077010e4a8c25692a08027004c06a808704be006c06880c50815006e043801b002603548d380d1018a1264850401b804209ac0688013018a0984160868d00060354ad98103003603bc04a808703821814131802504aa097c144828d02a236340a785170fb61944953923b21ba10cc08682a5006e36ea0a8c02114ae299c3548206829f0344001826304be1d1c1c085bb262d040e04a802102060a9400980ef010e03440e0800304c6097c2fd80c504d247bc8ba90b705e602e4308861b241a4e249084103810e008412f826104d2477a00dc2e70027040c00180d1058a3c5404a80870042098c12f85d31496004c0a78a6680270b1404380d10036097c0098b8b0ae61f6c1c5410389ee02540688003058a090c40e8cc5131e1e244cb8f15010e0084131825f0ba6040c4b88975029f09a40fc4095812a09841318003282e053c068826304c2000ca0b82eb19420572043c08701aa000c13080d105d60b9c1319417194209c40ae83ef02a20a0c0d596370b722b220d5c0e111a1057654384f31505054652584f3148d035600a800301a218142f986010bf64c5446f809b8b660482043c26d038e076400180d51032034404d826f010e295c34f9385153a170c0d58151153613d454f85590ab60f220a8c02104d2054406680d10006103c0ae953b1146082c11d8ca1153d021e06a80d10006098c12f8d8d010e058c1c0869f0541021e04d81c7153617140a8802104da03340ec840f0036004c4db8087046601e40ac94eb04c609841e983d1204909be0e3809b02a200840ec80d501a2000c34f826f04d25814150c5bb294109be131825f04c247741e791ec82a30344131825f070605444db941114ae0e1c20f8a3682a30e0c131825f07260eac52b8f5f1549026e0ec826304be0fbc04d8383074a0e9c2ff838301a2098c2fc82af069d026e04d84f504d9026e13682390042033400180d504c2026c0a882690d3e0b04058826f054203cc03e8ab2854308e44208845111222ec4a787d50845054606880031942298a04dc0d503b20fbc13680d100063284001881901a21a7c9c2809b03562b8a04dc01504c6097c6c6809b0c0a17cc30085fb11be098c12f8d8d04720084066840f04de291c56a8151106e218c26f88b511d62b1421186b7099e1f4cb98415184c6097c6c68ad502a205641bc83af138d09be0688ca10005)) (q (ReplayFast.packedGroup 6 0xa2236d27b209211b4940496190ba4daa4afc49321d90a1ea1787810e8e0a1a4aec11b0a791e6e3cd94e692b71c043ce49559f0e569c8e049538baa54220b7c01702dd254609194669297340463d870319fd1cce41187329293208ca174945801611924a0c78304fd24fe12081ee927b24540ba4631876218c43c04937a3464634197910681f316f428c80f8926b205c2e44933875e51ba497c11d005124b66ad874d06bd249e59f8b2516fa2c4cb168b7a846f08dc58849218f320d7a48fc56f08c524563a7874b06bd244e3438174921f20842ec490d9016203469d416f803e05ba485c4c5263d24163b6877d02e9240e37b879c91ff23fc8278469209923fe2388477252523ee23b927a91ef000c1c288ae91eb40f423b926491e355442b348ed847e07b2475c47524c923a6b59893491c74b7c95d906308d641ba0d3d23f11c6069c81648e388d611b481848df91c6237c82a48e391be11c494f48df88de11ec82748dd897e1e02446c187031e053a0adc15b111a4a4a46bc64b0709234e99890f0919f1e4445748cd8e8e1e02464c6471e6d0dde13381f7098a0ddc380835e917f16f428595a8915f1c84452c8170f9122762aa810a9137086444bc21103e122563f787e50f0122464488fff08f646da448c47508ee40220f4c1e903c6053a3bdcffb07951b4e30f877b0da6501a447c16f029d223694f8479209d222e93783432259221e38d8358910b12fc11348838f7e1752440cce707912196017865290c746ac23c8ffc90c313ec63e485d8312065c0a7485b867646ba42cc0fd01ea053a427c05d2b55138627c84e0907f32b4ad18d2889c31384660483d8eea19a41e583c90c7658f23cbc7390f2d20deb3c8b44906b0f74160482f898a0c52403d4611ada18ec33447ff89c613846b947f789c630ca3dac7b50fee138c70147f78f6a325427c8c928fd71b44af747e38ac6023a3edd2c308451f660e88bfa8faf142c2c743e387c60ada3e8c78f037d10ee209843b02e91ed66468c8509ce322a3d9c2eb02851ec62b181428b2f16942cb8c28837306e40dac1b500511ebe0b2811c8f2f09a41ca93388f270844a3f40df848e037c0a745c19e7a17048844693890a1e5c34984d68a0b0c1428247898aae0712010c02105b91e0e0348065029d1dc610c939d262a1aec26a47658c3250fa3b1c32f268d1d7e47b93c501b11d0602087048e7b1e443e5473b8156053a399c747291d07ee117839b03f51c361a194808be3123424586870b190f3e1e781a485b70b6cb12400b801617c22b7c00b0add177600585dc8c6f002c31b456d801615b225dc00b09751c2e005973c8e0b002c9e640e38016038a380c00b1c011bfe0058e528de7002c71f46f180164cda355c00b11291a9e0058d508b8f002c2e3468b8016398a337c00b25e9183e00596108bcb002c37845d580165ce22e7c00b2e41173600593da8b97002c66945c9801651d22dfc00b1d8916460058f388a83002c9e4405b8016016a262c00b0de5130e005951c87af002c1eb44bd80164eb21e8c00b12a50e2e00593e88607002c1e8425780164eba113c00b0715089600587648223002c088417580161ffa0a7c00b044d01ce00585f108c500b6a2f8380801705d42558763001619bc77c8590801713140ba800b0dfe124c7c9400b82ea00b42548493098a002c355402d82ea186412b873b0b92173436f943d0e0a4d82005c1750c32095c01d844111922464466884f1186224c039864d005a01c439d85c90b9a172c37086f5020e12f42f288f706064d84386840d1fc608ac401800b2686053c6ac407382ea150401684ab0926131470485bf00e6130c1568297033608922dfc28d098513160ba84ab0952221477d8e1e898705d424984a90b96173c74b88671d05095e2e785cd005a1edc0ba84690b9612a42498f7710ce3d9a112cf0b1df637d210ac06128b505d63a081748173072c05c417582ea3d1c10a84991bfd085615f821484430bac754421582ea1dc47a341779916321427384e9191a0bac59f4175910a3bec7ae84b11bfd014e2fb85ef0ccd00b63078053052a00b2029cda3005a19bc2c880530e6605dc29487550e7639dc3c185410baa1dcc73e8e9d08da1a9c9b040538cde1644029852d1c51014e016838326ad00b6337859104421cf41108da30ec637a412b85410baa39f423680530e0238a4216802d1afa1cec3378591044a08542e7852b0a323a7474486190d4e0364084943d26c2230c46688c90b7e05d446d884f1232399caaf850f269e5af434581a30f0a200c7418101012e130c07889851059095e3808e29087a00b426242218442183c12b87890e021d7c21e866f0b2217242e6847908da159c2a0852b0a3205c42ea870b1ed624ec72247898efe1e4a12bc2570e821c0472142578c1e1d8c33785910f121d046ff852b0a323d8c7a6861b0212095c3c9c2990a81095e2e785cb10ce3d1c218873b0baa3d0402982568f131e243a08dfe8f1312c43a08f5c8c1f19bc2c8860f0a5236e2307c7631b2a127c25b8dc3110a375a262c73b0cde16442e485cb1cee183c295851912aa3a7474488cd11921a9c084884f12321c34262812a8f071cec33785911cee183c23c943d1d12148c7238e9d0dea39aa3b1c7631df619bc2c885291e8e12a415f8f8c8ee3125c7ae4763892e) (q (ReplayFast.packedGroup 6 0x15ba548cccb095e35c2547c4a7290212ac8544a8d8f7e1ee449e4a8b934652045188a899ae20a3424c92c0950f2d6c4158700950b02bc9804657842e195a541c4ed19392a0626884530d76360253fc50b0b1929f619e8f1094f717aca1d4a79862e579c3454a1d9192517cb4f93c302e9045e08b8a1c94ef17b415b493f836616c449f4a73a266467c195924a933b046408b899d06250e7e5a4865d0cb232321ccc683091d0e1e1cf8399070e2efa4f4c8170f01207640e89e892271c7c5ad46838d06244a538c529091e146c2c6417f824605fa537d69f08a529b621a84528e3b1c745ad41fd83fa15ca535c241286d2266038855f0aaa56dc3db8cd72bf202cc68187b502460fec9fc817e8dcf1b9c44c8c7a8f6f1edc38386bd035529a61d495e2926b24d41e047fb89a2133ca8a8211043e1fea533c791056d299620a87470e01298e2f58e6494c316dcb3948dd8d42237252fc5a31861297652681a494b7197432d8d1694b3450c8d592b1254e24947588ec694af205c3e5493d882a24f252ac3a5071a2f22529c2832cbd294634d8915149f0a0c3794831ac2a36140ba440b8e8e102a3a7c74f28bd1f8641887e0949b17d42f6866694970a0c3258226949306c45024a47815e37447744a458fe21bec21a47138bee1c4a3fbcceb07e635ca059c0b318561fdc6204a4387fe3342520c4e7183528feb378b88947b196c32e8c44947710d426a440390de22c42014a398fe2135251bc30507d226563f78994946b17f46a647958f2a0cf419291288f2b494c19591428ebf0c141f34657841e07b221dc81f087502e619e80b88c0f058c32b43298652181a1c4c14b07110bfe00182fe8cfb00ec3af43cf8cfa0f3a185c795061508c611893588d271aec349473d903a1cf2217c349085d271637b89c48717099c1c54a338c8e05d243ec39510f9081601c82048b9719ec2e5440bab9e102a518d213093242e2517c3ab16d928b619e833f226d289e076814e944712a42499286943f289c50f487b8cda365a1cbc87b072d254611589509383017c4e04a139426288c1fe83ff180522661d28bb8860337bc44c830092d325a412f83788b2f12bc25390d6892b12542cb4a2b97a2048c60c4a298a5a5062513c4a7095a49ea245c489091617d400b938e944b37048cc4a2398fa100460e4a13988634541fd8c9e8907573c24148c787362f8234ac8c70d2926864d08a13095e4322475c8eb24d5288624e9284943f4a2c2549276943b04640a7495f874a113c4af4a1ba4ca11a4933430b86160f9a20ec0030839286640f8780942f40fc25b9048942b559c0df4a13934249da4dac9b517b1257e1d2895f179d25be4b78cfa942328445098c7d07ea3352509cde307f631d2508cc1d1bc63042470c3fd10122382507d4ad03b525764ae8356885710ac6384025804a336a506cee919ba4fd2505c3f119c51dd600185010eea4ffa504cc5104d232a2503c50112d5281605582b694072ffc63d83ff1921257e1f889748b2f165c636895e940311c4938492d925a05d24ffc50104ad27f611a852787fa149a06fcd8f048e1e0c06f938e93f71ae462f49f9815a122a4fbc783271d1ebe28c852d0f5d27d605d80c1005127ce24b905c93e3159c4f7c51f05f9256e0d9895a93db0e641d38b4893d71e444b549e98f1e05d24f3c7f10f9927960ac947a93c711bc838495b84360a940d8895a851f278c14a828f22e9278e7fe8289202927863b98358828305044f091ab052a41524f0c29705363ff20a0d26b232e0a6481e4131828204c401449df8a6214bc8be49dd895212c486b49db88e246c24e6c4131399276680b82891ffd275e9d3903e93ab3ae413243d3ac320f4a339c26705020e2e0fb838a87a751941e94431886219ca4e9c5b1091527463f287f10db5262e4c58bd1074e2f822cbcc6d21c9113622685971862166469c49cf849e04024e6c08d037221724e5c00303e607d40208538939306dc2c549c7a352414c14c92a8938b0f8408c8318938714cc04949c1882a0dec014814f02320e024dfc16f029d26f685084af235126ee0db862c93472e344d190a29373124c87749b786ae50dc18c49b5872632c24d9d04525120a648ce49b180b224fa4d7d01d095e129c6b84495895e125425390e2911f12f44474933860a24ca4d6cf2f1f9d269637189a507320e845eb49a5934a2d224d5c0431d211d363a6864a935347fc8cc828d24f1269e148829722ed26961d583a7176d268e5c690a49343129c25590ce854f0a9c84f499f8c4e561203bc15900ed2676209814e92fb4c744be499b800600543e44997932e11ec23b927893331f9c7174997a07e11d4823499586fe38ec1c041c5838a159a4c9c37b06c20f224c8d1c52005263e23d9000931b11bc238900893170eac1d28cfe931312348784987882a0d7c48a84c52bc12616b75969a9307322c9fb8c7a930318a4222497f850209fc2f58ed092fb2d241d38d9292f714c41ac497982da1d44182838092ef18ec3a94975889e2ec24b5c8190f910e464b58be117820e445e849738baa13141ab49718dee0d424b7cd3d196e594c615496d97fe168c645496b9cde0e3c1d48cba92d324541be4967922a51ba493c92716ed259648a8380924316449c3461d8c321874b1091d887db0fb43ca892091f723ec82449638272) (ReplayFast.packedGroup 6 0x3a4b274acb963e59d45914a0381f2280a564d64919fd032e93c80cb207d2b1e054848e91e30ba456388f112992b1e7fa86d512e9060e001881903052b16054814e958713142ea835292d725ac1369702958314b43e74ab1a1b6435c94d84b9252d28864a68d091349126e24d8ab1096628820efc13703be002c014449ba4f64a2c24d92868a2b145476c49d9a04212a49d389d8957f14b42958358957749e481f829923312ae617194b0956f3e3caea47298e2e1ca41af4ab58b6a58e2559c0c7017e120a558d277094249ca555c60f01912a66001838527fd2a5e7af8386945f2a5c1d28a2e952f2c441d38b1c95270a3c1d5c4bd0756113a548ca9106720c8c7fc4a91a0760c7c8064a5586a22ef41ac4695826a0c0a30ac06d0905110630a86950881288eb8581ba93af288cb46927a92eb408425489d6889f113c4ba8bd907e22f3a25ecc150979270600c89c0936b29544da4a8f8d121e7253cc24f1a2529de412945c94d716d43e74a678c7a2512532d5151dc90e864f68cff074231ea52ccfc921a20a6484f4a4b89aa03a4a2d4a1d8b220d7a1bfc91506fd1afe35f8a1c87270e4c1d58cba943b03ac16e4a158daa43c2502cbc1072a2f824e0c017037e1e0a387d5e127bd020601980808e1306fc00545df8e1e177c3844963829a258a1c3c38713822edc1c68bb493830e941c98c68935710d40d549a3a8b6006464b459f8b3e2e52371c6e317c20e845dc49838c7a199a445c88b232d25b608b8316911f23447544835951e2a42418c4f709e62d123fbd6872bd51f2684e81cb22051ede6098aab0cb212f2375c4ab253512f654b8cd907f2346a187c5bd0dd103e607c8d0108023062016c08f01f612f4160802d0826105c187930701f643c225ec08f133e03ec016841507921dfc15484ab03ee37941468e14861f010ca188a7708890ad660984f919d900b601683cb061e1cbcac2802d07960c3c397871b06920f2404782eb02860b8407d94312b3a1f2416087f7097a36342f482b5091e0d7c48a87b72a7a192c10b86ea8fef023c07d82c107961cbc38d82e101ee5674a588a3b11a51f2604780fb005a0f2c187872d0e5e0bacac4852b09291d1667f865919f90c3e01683cb0792023c07f80f7286256741878041068e3d5c4e08d8d0fce159c3a0c52d28190c3e01683cb061e0d5a2d6c5f513110c3e01683cb0792569404782e101f650c4187899f05820adc2f69584861f00b41e483cb06de0db41b5808f01ee03fc0a795a505c203ec1878585858212f677490f0861f569404780fb2daa50c41878a61037e16a429e858509290c3e1878a4f03ea285429e430f85d620ac380831b0286159c29f84bd037e559c29e8d81061d12f618d814303ea4c5428c830f897a29641878a992902268a25ec1431516344427684ef0fed0c3e23a8a30805b1ddc01640f987fa0fec618405f95261192016c02d011e0b8407f80f701f65b54a18959d0e8a0f043a3805f00821d047ab837b0986270418b8e610581017e047802d05c203eca18877d0f92023c3a283c10e8e00b407f80f701f65b54a18959d00be010c7798029138212f441a83170bde561202fc77d011e1d141e08747005a0b8407d94311fe6017c07c82c12c4a0adc344890481f3023c07d86e90aaa023c2af874701ee50c4ace85190b7a03e44d5830f1061017e1e0808f05c203ecb6a943114d624fc447805f011a28741c082170b591f2616087c90d12299a447d6cd0d150c3e2298a3b0fe20c3a3a2c08f076200b407d83830efa157c2aa87450a5a14c43744745811e03fc07b96d5111e0b8407d94310e8a25b40df89831357023c03189ab0f6e1194328856e9307023c07d896d2daa50c417080f71306010c22285ed140a0b024c1c2eb1306134454085850a79260e3748593156204324b6c83506ad1d1653596cd12e626da016c777005a018c04680410e8a26ac04794310efa1c042aa87b708ca15bc328848e8fff554c9418c90805b267c016476d8ffe355c27c8d52805b157c04780f701fe1db41d8877d14ca1dfc3a382eb2daa50c4ace8383005a01043a0852d07ae3d5c1bd81b10702382c79887f10bde23cc351489999223224aa98982805b29943a3808f05c203dc07d96d5286200b44b68899091e19442d788f29133023c1758cd71a9e023c175889892db023cb6a80fb01ee0b8401682bb05d650c435185ef149619b418b85c112da23a4529c4ed142525b6aa7896d1305292e4a385bd092900b61759381281229ac2dd82171502298c53c802c8edb1dfc2aa855f011e03fc07b96d5111e1df43b6870107820c6c170955905760baca18959d14a60d5c296814b14961a8455984d1091e374455a88e909de304a55ac08f01f60bac54489bd290257aa559c08f01f650c4629849494970bac52586a294a70bac4e2890514a617bc6518605128e1342558cfa91a052aae609865918292a9655684f515551ba63748aa4955f13dcb334aad9d9e13d426d8b649557136c7d485a117112aa65ce83f316b92a965f492cb09624392551c6db26ba58520c1c69f03061b6a550c70103492a7e07d82c09483304c6768fa914812a2667684f31825170672085c0937312ac4dc4a3194622a244d1495b92b607b254ec79523552a6e85084ab23492a6694a849921ad2a5e60a8c20952b0c24b344a93a786)))) (q (q (ReplayFast.packedGroup 6 0x1574140836b0df5248615f8ad500061a6c3508125097e24843bf8e2b070615541df85631da63aa425789af135a2c742d786f3099a36044a38425076a26fa490c2bf15aa38ac001869b0d42049425f88170e3e1b742aa810b1d4e24843f887bd15d60b7c1da8adb04fe019426a4aeb94ca0bba490c817070623cc1c58b8d05020ed417747d1800604840a485388e17481c145904c824b04943df87b900061a6c394838b0f8a2b5415f870a87df0fbc607470b9c5624844d7459789e631da264c597138d049615d81250b6a502c2b0881b12861f2c580824f0796154c3c78aeb068e2eda092c2bf15aa38ac092842505ce109c16f84c9075a0ee41e2870b0b7614b43e88ed32d760efc255968715b330b42798c2a8e17000c350869b0ace1fe45848ee48993049416f842705ce109415f8ad51c560f1426483c7032a1c2c2dd87d10e7b3b4c5958b5e8e1706a439e870b0b8220c2264c12505be109c15f8ad51c561a6c3508003076624542648adb16ba0712264c1250766159c00186a10d3624541e282df084e0b9c15f8ad51c562c2429681c50de652c42648ed315b22d7a584c1a9160220746bf845901ca251c2674adb83521f2c40e970309291d3626a80e5128d049615f8ad51c561a6c15d8adb06362c245de82e100b204941e481990aae1aac4a083c501ba37842308ea71515049615d82bf15aa2ef402c93d90d362b6c141800305c20ebc52881250aba0f142b389ef1b1a1d341a38e2693df52c44f7917c89b73ea427984db0b4630d25decb091dc92e6676e849496130afc15d8ad50d362b6c0018b0905de01649d580e127b20f242b38d7f14a22e62584c2bb0d7e545499180030d421a6c48a82bb2dca1afc584827b173304942ae4adb879606640ca83c517323b940808de10f6a17042f18ada97334ea417786bf2a2a155c08541a98fd206a2575caeb07912d3e08b86a695b75aec1df8b4f15b62e6254ac561079504963c58125177a2a544ae4bbd8a3e0d1c37d4bb79b360d5a092c7e7024904b609683c2976b4c8c80e4bb1871615725d6c73b067e562a576d6bb15da2b725accb5909ea337a5d3c33f067a45aa595d6bb077e12ac5a74b0784fa2c1c5954b99893e26425cac61f1305079e0f381e1029d2e4e0758ee4971b0b8416f859316392d7e64684f7167d2d763de86f30ade1b02233c27908cd2d6e19e833f22a52d3e5708341229d2cbe81b91f105164642518d017051a41824d6ca310956124c4d64b2ba58211ec82e45379b924e5c02c82410a6e053a528c4150d422942590c28b20552c7e9cb8a4e963b34447d48db69613099c0fb8a4f0de60b5c1774b0788ea11dc83b4b05a58212648734467882a298c23393a10d7e4c041b8867f1b02053a581c59126f12c0600186a115ff0e143e54afda34a493c196929c95f71bdca8c48d780061a8446b43e1829e0f844b64af986f60e0246bc7cb0fe2235a57bc3e707ca2bd63f2965095e7095430d861125a12bbe5be84f71a852bb6192833f20760a649304aeba77e0bba574cc6b0d7e0bba573d5fb2b1d2b965e08079169d282e5058d008eb3113c03f80790eb12b8e0d9858a95bf55f456f4ae1a3764194145921a95bf0a044a089c507152b7680691d7052646023fbd1110682475a201d4811ae21fdcaf595cb0806192256dc33d067e426c8a7849f22bd2b6651884930956425c8da834121b12b5e9e7802c95ab5164569c2e715a3066c0164acf8212178243dc3570a7a21ec4ae499d8b9606923fcc7ef0fea1fe4496462d8cfe18b218ac99d06292b36a8a93230d7d2b2635f8ee4958719b418b4a998cb24b12418c8311bf92a4e09f93e685373f1414d90aa951f2d7c1f88b2e8f330c1449987ef07cd1d7e3cc875e8fa30a041c5879104ce07dc140827f12820e2c00b80190fa1288614a829b239d174e09f85d28e775144b6e92bd08e64b422e9c73b0ba5276e254849725292766433849489d330ac2748c248e13017c00b80190e1125d629987ce839307247fa40738016053c03980e500511e4e48a9460839307242b0879292e314b437447938f261b544ec90d28f271b440e482eb0f2604fca3697511d511e4e17581c90da2155c00187930e763694ab184d51d511cee06380bf06c24f9a053c0a70e7523d647a89db1ffd23d62348477200123c6089868a913316a42ec40e781ce1182124c465128a005c0df41fd8db61acc35a81fc844f4354255927c8393089c7fa40cb8196072412442278daa22642af82269133226417489a512e922661138c8f05d22afcb1c897514422a4a430c86116791eae29589a0844f089c7fa4683aad64a443d5928a8cbf0f7c547430f82d62b32113c8f10cc2197c40f82eb00061b443b982e3044e105472a8173098a087ca278a3b1d51089e17486d5061e0e1c1138f190551089e47882e9061e0e1c36a82eb103e1da43b986d1000610ec330865f044e1c2c0ba850b21a64c2c44c88f50ab602fc1cc89d68ab72b2c27d8a12861f0ba447886d100061b543b4843b0ee6198432f8a9912e20c3c15490d327c626d423b8db31bb21ea46e9430f91e21b4436a80030ed210ec4b8865f0cc21dcc54c881f02ea142c1878a150d06156c0a58ac2861f1984001865f103e1da40ba850b061d25c63b980b112e20d4420386f092e325c452a48c79592587c4638b48959b) (q (ReplayFast.packedGroup 6 0x122c21a88d091af2d042718b468e130af43848c12912f2dfc58a86e516c9173e76985ce85b30b6413f4835951e2db212acaf304aa46ec30691b68ff713bc26c84f117091f6624584d48f9344e41a1929c8f07104c18847718c2217823a9cbad02b51cf6182899507cd1c664e0938e88d7419c83b846b20b91c2627e84e3147d16e634d86a1082a245454685b88e030f7c47846fb8aa653da0efc1e503bd1a562ce8d6e8cdf3ba43fd466b8f721efc337464f89aa1dc444b45cfa61213dc2798b768b731bcc46b4597868e37422bec03300763f6a086c10d09e65aa22a4c0bf0a6f031c01444e78f721efc38c8bb089b7099c0fb8694892b31cc63d83f117fd119e26884cf01d25b1220dc78306e2289a155c597142104962dd81f481bf086410881ec800f106c23383ad084e109420882bf000e298418d85530abe0aec56a8125078a037c5318a350ea61c0435186091d4e2244b448943128a0aac2d48d8104ca1c24435887f079a2c1a233c12514c60afc003855305762b541e280df1d4e042c574845e8837106c16f80070aa62b5409283c501be0afc53189430b523a9ca588465002e251c4d6441b800e157c54a42718b6e0e240fa41c786da0dbc1f082a5029d03e60e3827081bf03e40038125057e037c53085b7048a4c3c98b84c312861ffa06fc0070ac2154c2af812515aa0aec15f849508221094173842705be250c29685a90a56298c51a80df06360eb41ab82810ea62a2c380894708ce3a2a06fc41b01be2caa24ac00701f2049415d82bd14061254260c52b06922bda24ac12501f2001c50182bb057a15842af842b0791119e2098d81128e219c1f5894501ca28e2215c3052b4a14b457b441b969232445dc8b3f190e0e7c4018bfc857b193c50582bd1485100e208841300490fe61ff8d74857b0f341fc864e856b33f46a183ff185909c619f8229a1160a2c91941c7867e06be14c828d204503e600380f9029b157c0a140f995aa0afc07c852b099103e600385610abe2b5409282bf14c6053418d801d01f22a6a0a6c3cb029a0b7c4a185b701be5aea0a6c39f003903e6a4082992099037e140836b271e52cc38885c0803b46aca409298800f001c3bf801d05ce3b4c56a8007003a0ed41dd82df05ce109415f8e2b024a037c3bb8a6316be13042968b2a81cf0a347ee40dfa646250462f821909aa3b9200ec0070efe037c15f8ad51c56001c09282bb1d4e5a9407c80e705de01643bb8555003a0ad433683e5029a0ec41a385bd10f5053652996a481cf1afc2aa877d0b9e039c22f40f9913a3a9a06fc0070efe03e2012c0df17f609c40124139ac4e31fa07cc007024a2b5415d82bf0706158c09c814d035e0b8402c87770aaa007450195b701f25bcc1d883bf038e08a41e6866d07ca11341a38fa9080628243e48c188453113c3278aa703a2072c77341af95920bba0a6c139057e0aec56a8125000e158c00183830aaa042c0d782e100b205341e08c5f0a6e114cb7980b31a06567c65e8d4318ba0af469341af800e15540858aea829b0ec41b583e50ffd04e615f82bb15aa001c2b187770aaa5aec715838304ce042c0a682ef00b206bc1e0894118be08a42298be51a062a9c20d88b9116a214c4448e310272047c7d4859310f506be1d8836b035e0ece64584f3191906be86284ab15f905361708a648273315c9e58d208253350c69f84e71a4d037e138842b17f5006eb5d85e30b81001e0928ad500060aec15f8a63146a4de400380df084a0b9c16f83ad0502006c09489ac80370c6c00d81390b7a19b47698aef16b25aec1fc8c2b09ea2c9209cced31069006e0a5801a81bf037c1e480df024a105409c8a870ea2159a09cc007082a037c092882b14c64de456a82bb057e0e0c2b3816d0ea21c0409c82e100b227bc51b87d92d7504e617781390a5a45f456441398ace000cb39825314ca05b420a85490a7a04e41a3814d1b1a01cc2be82791375037e0038ad500060afc1c180df0a6e4eac68884db0219037e15f8ad5000e38ac1d7812514c628d415d80df05922a1a06fc2ef1c560ebc0a2835701be066400d85bd0c0a2e4c08b40df828a155c43d4007824a298c9bc8a3515aa0aec15f9509000e037c21282e705be06bc1d981c50a5a52c439e41af850206bc98f83130cda50dc2de41af9da62bbc33588310e062bb206fc007024a2b5415d82bf0796037c2d8813f11da08fca008059128e0bbc9808ee481bf0f2c715859314c64de41c185bd0cda155c0d780592756037c52096ba835f0f0c1e582ef03323b94a8a84670d7d001e0928a6326f22b5415f8007084a0b9c16f85b90ece07cc0d78947092916e653184c107663b4c5778831124e132420084f51855130614089ae800f0afc56a8e2b024a298c9bc82bb0796130402c800701be16e2260ca352a120bbc1e581951dca14f4a8a84c10d7d16e680e96bb0df616e2490c26916691f6600187d90a6e2a223ecc2ef0d7e340c5528aaf15511bee509866d187d16e680e96bb0fb20efa00dc01b136d122e07285b8824b04942af848a81cf1afc073451987760bba245c12515aa0aec15f838312420b9c02c93d909161dfc001869b0d4212fcb5d8d11135e164c2dd8b1f1f522842245c92105c2049415f94b10a321fc43de878f08a6122c24a451980061a6c35084bf102e1c7c479838b0a32) (ReplayFast.packedGroup 6 0xbfa014c01b018a1ed200dc0dd01f60bac3d88029028a03741b0856302c6091c20a860f003605c407782bf05ce21640018133009a081c2ab89e10a661f3c1d983a1140600ca1d9cea71122042c01b4207832a00a606e83610ac6058c00d82472e32081c2ab88d50ac20e0c17582b90052042c2f18ea70896280ca0b83b3086e0fec56c444b88962a7400e444b95b61d149fb81178b462b62014c00301ea030c20a860f05d61184753844b0052119408b953c88c35aec6888ad907f60eca225d62f0032105442c82eb11225a942258d1108c2164c13e892f037a131a230cfa909de3272225c33d14b65a9a1b0c0dd01f60d82019d03d24ca49bc30c8032886f590c60c430ba65e0c2a21ac7ed29a50d8617380dd057e030c05e80030036158c1b08437028a14b44be8a1e86c3158c2b085570b0a0b9c17080dd057e0ae407a80bd0006030c1b080b100360bac1c181950126216421a844b08c2168c7d48d1088c32b6c69e8cb718ae16cc695443585d6050c0018ea7086a06dc23084650eae26b221ac2eb02863a9c99196890cf255fc00180192bae19d46a7845d0c9614ac38d872d203a10d41af84850d29192e0a184a909de2aa22d9d6310f2d161617382e100360bac2ab85610ac6050cb528585063619e40a04585adde050c00e8d1115b616cc225cc2717ee30bc6168c09121a19643cb427d8c9626da040ca01207d00ce0408033107508ee815827d20b90676967847b20c503765758003033a087c06d80dd026603dca0c419d95d6067417382eb0ac62bb40428003010627340c481930ac2155c00d824705c2221c55f8359069e1cb411d844b162e1354086423b905633cc5a7823b055106765768585000606240c985630ac2155c575801b05d60b8417387ab08962c5c26a86af0c4a1efcb3d819c8d5f0bac35747ab92fa2bbc3d5833495df050c1cf8dcc8b0b2bb417080850006020c4e6801b0b092bb6123810095b72b6c69e4ac58512485a4fcc0cb2b160ce439d49698b0227e2493c5fd0c0d0b7608582dd0d7e588a419c61910651fae2f787ea8f6b15841238ae882bf1ea4471401b82be03dc794801b055e057cac285f30bda17ac17580850106155c2b0885d0e0e249c08646af866a1ed20ced4110d5e25a20b0cac52dc1057e5768247003606740b0815f00060f52576c247003637240cec5310339006e0cd801b018a006c09f8529136126de60385a3193d006e0ca801a925f26dc4974a61985a169c6a144e389c632fa00dc2e715da0bac1e2851b0336158c2b085290a5e091c0b88679082a006c72480f50f9e4d142f78aef0b820e7c5308af3942613b45014aef8bc6045c18b901d2a861a5200dc2eb275202cc3da8d0307f6006a52dca5b07f628f2576c19b03161584294852f048e0bac1d7972f05c22bac15c8e4901ea4d144bf87cf203a0d5c2f786951d4631e43024aeb848e066c9d482eb0ac20432574c2eb27520432185c30b06bd1d1652d874495b7197432c8d3a94c329849584ac98abe16f2562d1cf051248aa497c92f0b3a326a11bc1f9046d27760fc89dd04662da208ec21f023a122a490c92116a127760fc823717a51bae4ee86ea955f12a47eb49f393e6418a375c6eb21bd2aa6b608ae1229e24949b29748954f12744c84aa5abae12c41df4a95952a4a6254dc14b28d92a56968925b24820ca4967482f896612748ac423b8956129c7074237847608da3c1c783105d17c62f8858a951f2cf47d48b4495173f4c14c90a8950f2c2c5d441518b4e0542542cb2d0b422cc235cc6b92d891efe3df87b90d3618944b387930dde2ec2497c9b7180514e629c892e8d2b1a5461f8c430b3630f20dac3e504e606d209ec18d008a061409e8aaa94670a0462f93c31465100e20a840312fa3bfa325c5a10b4e300a285c1750c96142a532c1370605286625f8a1894c3450c8d5893b254d26e64dc8b04944328848418297200d28a6012965c91bb28a4521930b08261312054c0a914751c5e38b87b90f7e2ec21bbc69b0f862372176c2ed06ed28a6a888334821b353c08646958b461a52273c25f09cd026e0d9809a88170ec420542d980ca0b6228ac5b10a292076208881c898f0b8426349e1842e28a241ec3bd13c118c6310883c86ef1d1c318426384c60dda2edc0a50bb5266e40b899a94a70cd47f4930a94870cd49f0930a945b003c770488b829204dc014431182264f8457d831090b72a1435f478b903659aa0b7c62d02de251a316c62d158a251a3a5c5f70e965782181c26703ee0c0a19ac88b0f160cd442d9108866b0cd419991149117222c51691a30682441a3fcc7e70ff129061588f30947f465ca409264944f08ecadd478b866e0cc419c9146872b0e9c1ca8b4c8e130564ae246958b4e1a52138d36f0e1101262e78049057e09c2384c5b703e916e65b7966f16c20fc459840498b9e0aec15f80070c4e4dbcac283c50abe158402486a307963fec57483c90ebe1c24b5d40498b9e001c31385610a52157c2a983c5088a56149b78003103659ac0d4878b0f220f2c40d800d05760afc00380491ff616e4574846094172fd45d783ff17a901260088049189126fe6b483ff187526ee313936f024926de2ca85a3180126b646884d10d7a11924cac89b0191249e10c89bb09a1156e2ad8a0288cf4c04a58846691af235cb8d9538886b))) (q (ReplayFast.packedGroup 6 0x1a0c84d8e4922da14a43a54683895e1a0a3a5c4ad22cd1b4e00d89088d8312a48a9469786360f2a341c52922cd16962d285a70b4230aa2d2ca5f1a7d139613381f71b4a019403481e885bb20dc27284fb1925019e08586bf00ce0b722cfc5a50b3d199e29685310cce07dc0588e8501f636ac15f828b1ba612b46e546678cd61b0c29980b1057e14c41548dab055e241c18d8f1110da245c7568fbb1e6a199cba48fb48cd707dc13384150822135c29886ad0391199e73f8fb48c9f1a0c93792690f4e49b2318cb3f09ea322a2edc6250d2e19aa2e5c1b10826173401f94368b8f269c4d445b380360f2a262cb2123c1071e26281c68aeb4e6c14b8b2886130c243a5438b8fde1f9c1c5866689171f9c1b78782879f203c1d39454855b1d3443341918036063c0c38aaa824f073c093408980c60222046c08d23f60644930828d232906468ca808d23f60ab426b8191207602348fd828b232906460c880f71e525c2492e803f0956431a156c28b2075095e17594588323497c0c8925d011a47ec8ca828b1e5240ea0c8c46904ad0236046819124c218fc17196b524c61ec41e74191a32a06448ca82ad011a0b7c5684191853240ea046c08d24c246540c882ad852e49320c8c575011a49848ca82992076064493182ad091515d68ca808d24c2097c14c903b28be55642f585f50336259a290c74713d10f3e254925c84af46542e09480811b18fc140945b00d2023486382bf24c6095c254925d0c4619a212bc77f0e450236a2d80690c7e0a0412f8efd0962498c36a941b0c3e0f3c391874704ae1b4c2e5899d0d82291400385211601022e045801b0119135e07b8dc4891712c486343e381ee51620c8d19515ae06448958171057e431c92b85c103960f8c4cf925c87c729f44258126854324b41f1412d8fce209c09641f98542026c0fc85bb143d0a861508f1501365bec38f89a4886b1d1c559931702e50a862dd9639013710d434f8ca12862023c15f82410136251c086884f054110d6650869f0b9e09040628ca115d10a862dd89ca83f30a8429796fa824b07e421140ed824a0afc07641498c9e4e32076c0ed010a5bea09bc7e71e910496092861f0c425bea092c0ed0b7604949879317029204dc21a80f70fa2005c2ba8665271200ca21ac0ed1942173a1e8c7c10f76175450e42a19c9226ea10ac2e328b503b607682150b760a821c2cb5b0b650a8635b869f10324e1400187cf0f9a07d431083850bb618f444d84d6842b1a7c40c938500060a8431085bb086a52843ab87cd00b60f441c2863d01da085406385db09ae04dc24540ed8b760b8c07642a18d3e5bea10ac2c1015e4c8446840ed8006206434f87cd0a021f3c310941501da0ba410a82a10392311c746863085434dbcaa481f4842b1a7c3e7852f047e000c40c869f0f9a1f3c31083850a02505407681c9032a062ca0081f503e2031c10c81ad0ae903b634f96f71e520854174869f10320bac3dc877507860f2c4158415047e058c0c8940101da053c15085c68837106c4a047b98f7220ae2dd87568f7316ec3dc47c985d650543dfc08f03911ee63da881905d6000c65087cf086a52843e6862107a214041c294150c7a0724047823f027e07c410c804d1d511ed640c86da8f63188c36e4797a2a220bc8a684a122911b36245888c82c35b84b738160862b1fb43f987ca828f051c02541c7838e0c5234bc8190c421ee434b86cd110628721ebc1592dbd0a9669d8fa919f903de17580f71b8e15540a141a580360bac5f283a51a0503fe2088415129903de00d943105d6293407f80fb05c21e5c15b8413054a06940a187731e520b9c1e296d52b3a03dc86988d327361ba45b38a8106720f5c1ac86e70abe18723cbc2eb149a0a940d28a9e854b0bac0a187790ed21dcc00d943101ee0a943cb84d519ae1ff465785af07311e5e07d801b1e520a941758a4d28622622152c2eb02861dcc1e280530036567479480f70c3e0b9c51d8797082a1fcc1548e2514ae0e1c29682a48f2f0bacb5b81430ed21e5c08647ab952e2692271ce131f42381a270c01b05d62f94681838f09c6138465944e380360bac5f2838f1992138c65b47978de601d23abc7e913cd18b626784d5043e18b23a7c32f26d11c6e0088019011503b602e80ec8b1f08342c746af883a30c233cc55f0ac20f2208ec2190239015e83e80571fa5199e1b982808a9b15342b3465f8cb635d220ec5a70b3630a209ac24103e604d40a3841c8c97188c222464180360bac5ef84f317b918762778a828b671f248d245878c4e001a2c2c641272115462a8847b13c5154697084712115131e6178cff1a6e3e446a2449599fa30b469a8f911a8511868e78473237d0c3e18785668897131432f81748267050c52681330c3e5adc52e84bf0de5107620e81e6886f0de43a7946e87df0864b1f93b087c715bc23243b38d2a40721bbc49506c310dc1fd83ee854b38d47838e6d1e3e11a438640ad852e0a54830404d89ae02b402682a4848f1f141bb42078f222292055c0ab054a1a241f14145947a30bc32c8c2c810323d4040833915220c7c23b925c8103412c040832d08d2491a099c5fb0be6199a077d6990512255206ec61d274902163b98142810728844d9404d8b0e123a019c003070a295a014c7f90aa1006e0148083048e006c09f8085018a) (q (ReplayFast.packedGroup 6 0x1d5412a92ff077e0b1425581f701ae5b04492956d10d6179caba41e181be195c138824500960bfc4ad864500dd04ee049800300d61b3c36b80e512e610e415f80df0d3e2ae432384d512b6091416940e5857e01ac06f812f07ba1b5c36782e30daa1a7434c82e901ca135411040e58126037c0fa8003296203942228271001a003c16982a11b0a00aa072c09303ea164c06f865705d6000c0e4838307960f044b281c7048a0394b5288910eee2e9c2788a8e81cb2054b5d83bf09565b0419e914e80d7024c09783dd0dae1b3c17186d5057e0aec34f869d0d32000c174936f01ca01ac25f8637044200ac26a9315296207240a583c10276024c107931706da05b44a2857f1eb24f0a09dc09326de079c4d7406ba6de0884049800300561354a5881c907960f241a38147122a3d644b28d8d15f201ac243805e81cb000c64782d301d20394445412f857e1a6411f81f30442000c097840711d904be049812f02760784366440781be4c5401543dd85d6023c15f8699032623b406f93150056088664782d283e70afc0f994cf04321a6498a802b04410b4e110810c83831dfc04983470226122c20381c106da0aec15c841105a6104c38987df1e620f7c1ee8175029e57245e68623099a43c2209c0930da21c042a04411868e1b4c36c84270e26290417741c1868e070421383c2880f10940c683ca85a7024c15882d311e1070698f81c10da21c4a201c3a92c750fd612285b72802529429b81f487b71c8cb9d43338086245a18ec6b72a2a292a163c2c722720abc8a28529095a4502163c2af09524512157c2af2286442416382991fc90b1e163899f22710b1e15f8912855f0abc15f9094855f0abc2559138855f1b5472490950a524504251913d062a144a154c7272d090976198831d0666441212bc2eb180a10642778a0284371adc4278e748427107c2b941f7a3764a743418acf258d024e15481f7012614bc298835904ae024c298852f03ee1fcc3f68213043610440f887cb0805095e0fb82572aca024a0fbc25d04ae07dc1578fb504ae0aa47d284b91c2a0b1c483435d987238c20fbcead03ed0b1e04987f3043602949a285ed14e107de30982571d1e07dc1498d9e855f024c313844484bb095c04981f7008609746cf82931d1d0976049804304ae07dc146828b1b9d095e12b82c704ba0aa6294809284bb095c3f682130bb2173c36a825d1f5612bc70d425d896212b47074257aaee024a111c7f92cc22a1a07fc3f516ad024e07f822303ee10b4049866705263852111c22305520afc12b84ab1b21095e154822304ba0abc12b8006855f0afc2558df284bb03fc1c182ae844709741548413082e088c4e1425d81fe0aa40fb825d080e36ac049803d0cce37dc70a8df11c363884160833f0c6a1b8415184311cf109761548413082e088e058875d1dd2138a07fc35d0c3239b412e84130ffa088c20a8417082203fc1ed838700360bbc36a856505823ba444743db8c3209740fb82670c5e19ac1ed8e2a8cd70bac3df462f81fe105c208801b107a19ac17740ff86ba1864736825d082e104407f801b05de1b549cd435d84ba07dc2098415082210b44e18e211bee101c6f8832d0c3237cc1a8835d17f231a463383f301da31ba30cc42d0126105420886ac8c271044568442d89560aa21edc417082203dc17742c781ee4e5a12ec0b10cce024a0aec63f0e1d0366a588a6e81af442c8a7911b07c60a2c7f340998c322f2a027c6130dc200bc06c876526c21e8c3d088c3118a19f437a822b11261d3c0d087630dc2041c12e803b085a035c1ed867510d2013c419862f02b9013e02780991059035e39c840d02ae041c12e803b085a22ac45688a9114224c410589111b0e560c06b862f0d8a19c416386b0927301e45ee43cf84721ce41e748339a1624e4ac141cb839e072c87d40d990660362496d15d16491e9eb53847b0f4d245e031808a922712ac84a437186e22502484c6a905991eae1d88172862b050c34d89130c3e4dbc1e283352de20c543258011001e0aec36e80ed102e158c2af852903521f2c3c8878f0d16251c49789170f564a348989269247249244849284922f0b9c2e743158a520c52489c9130285243648c92fc921712c429484ad21ed00160028264920f125c48349098682041c3708f5a920f37ac256852925c907060e0890a8e2f097c38b43e18fe60f82417c81b105d122e3fa848a8113010c04448d580ca351a11bc9dd0ba208da460c0f7011d161e34e8586911b08f42e895b70036289a39ec7990e79221e1358a369107268c9ef41df808a077a436c81912d51bde20c895e84e34d1413843e18dee0f82433cb010f9d213e31e8a2290970864540483b8c4a2a3241bc4f709be348a417c78f2cb120ae118947119a12056175863089131adc11040a9891e02a4244480d901620146a247f9845608b41178b1085f30be44c6898e88df11bc93f8471208d11be237847b20811f4600d83c0851f0a3c5f547c18ff212fc2b345ff824617fa3ddc01b0b9d1db6294894282531db409447b985d604323d8d641118234ea0fdc23507f64fe40fd47a79fde11d47f3478397ba2c4c27f8bde8eeb1dd4406880f19f51dd669e881519fd1d3667d84ff19f91d2e56291b68d8316e467684fb05791a0e3a5916d0d061b023a5c68322a60afc255909a8d07) (ReplayFast.packedGroup 6 0x25e12282090bb24dfc38940898a4a146c0048e49239a1bd49798089006b0a6484040098a52002439c8627088a003c298899f25fe1bd428d852f006a025c05c81cb0c36232c329892910e619247e182992131072e34181cb02120cf4095876f10de096410286370ad2251c97642599fb20a6487f40b98a5e14c437a8739133e002428d8035012e07d43138445001a0abc05c84af21c102e637a834302825aec46493232882042c4ef85530aae155413e83cb103a24ba04bc0b9012e26f205cc4af215d025e97f8097095e423a04bc6530c1a12bc85540358866189c222800f25fe015c05c90a92352443c8e991cf006a042436f860d1092236c9a4850d0ad214fc4a3810b238645ec04b848104b103c619e833f0d0502e64e380b90d064be487d81090ee102e630d80b90212178414c90f681730a648b140098e72189c222899f0dea14c428d852f0e764bc48e492ef00ae458430692a521e6178400480f101711cee39c899f0dea146c25790a721ea0a647e847398dea1ce429283330e761d2c87e82991fad1d2e25787388e7712bc85647398a4a474437a92f705320a5c8428ad525151cc697e892910e64edc4928fec8e031c04387c70f094241ca387c29909424b8a12cc25929b1149629486f50e1e1cc4292890b096212b454547318dea14a419987a50e3312b480e470f895a1bd4294870f15720ccc80e470f8a5212b49a285eb0dea1c3c2a9810b0e0e4072389c7e911a11c3e2e780fb0b9e0b84382d4b120391c06977829920f902269a285eb0e0e155c07d80888deb188c31e864b0cd200342aa95628de724d41e546f18b8209f22e2c31b0b890e561ca86f0892f2a249558497254119bea8a866e87232c3c41f84fd0721133e5a584ce8b9b11740d985cc8de32db41c68b528d6b1d5c3da468f8de2424c15f86b5225e44d4256868e8de31ad48978529095e44c235ac4ab21260afc25491348d1f14a4898467385ae5a7a338c5a7141e3f021b4c269129e1f741b4463585c20772131c63f0c3e098a2b5c0030daa281a0e1c079045622e445e8853108e082c0e181788a1f14041b6446987724ef2144c80f189503be4aa8289052e11a40774005867e186c36f88cb0ad6248c49488db10e6001428746158496176e4a183ca8b47005c30a459f8502220c4c3459985c609fa231c781112a1d1c339444b8c6641aa21fcaa72d810c7e18f835682d7118cb06816b0ce106160228185156d0f8e01896a286331a3c2cf8b970b322e7216eca850b46169c5ce417785ba05da02dc7731ede188402d87310a5e0f8c3e4851d0cc6155c0cb8f6d100e18ec35a82eb0e3614cc295834f0632550c36a86d90c6a112c21f825487b34f0c0f3405b8a5e0f8c31087730f92065c331863b0d6a000c40c85db02be016c0f980ed05d61c6c6c481bf04aa00fc1ec46e5837e0952370c889114e53fc48446cf86921c7c36946cd803e0c3415b44e989d22c92209c74708251b1629781c8809f1e9c448833d2d490006000804e8d630004a6b46ad800220e2105c00104151aaea5a8797067a0412353c89514ad1a2e94586c7251119f605f81de8ce307a46d242718c4209c41af466b8c7a198a2f2c09f01421792333c0d302c1191e0f986688c6f0cf477b4185819206140c682c48c6b25dc4e281748c5f18843b986648c5b2f8c1d28d008c33130c29b461393a24d9a300c7ff2d7507b615c8a4903d9171e3f88d8511a1151e01f81e304a903fe59180ff167913ae11a815907ae214442988e511725ca42a343d985c61e34a4f437196f22e7c58d8b8f0dca2daa196c9371aee0cb430042a7967e32142758c8c8523158416940ef81de487a0b0cad502c2267c14482bf09560dc415342898b8e26a20b0cad505220f6414481610b8f171c3a543d985222b544d483d902c314a4256816085232b5414884a907b10a46254828985220a2414b923086e30dc41448297217d0a468ea829122fd0dc685582912139024e04983708c1f024cad045e5812625822edc0930bb50646049819087a3024c1e8441b8126106a09ac09302691776049862c838f024c0e3413d812604f2099c0930265112e049844a8bab024c4fb450b8126142a0b7c09302dd17360498a328b7f024c555459181262c0a2b7c0930e31077e04981de8adb024c5a74249812609220f4c09303d101ce04980728a83024c5504537812625b2289c09314cd138e04989c08733024c1cc44cd8126293a25fc09313fd12ee04989528973024c42e44a38126247a245c09312091176049894088b3024c442443981262162005c093001510b6049856e882f024c2ee4415812618da209c0930ad9104604984ba880f024c38243dd81261bca1b6c0930de10d5604986aa863f024c35342ff81261a2a162c0930c1d0a8604985e484e3024c2ea425581261732112c0931cb507de04985be83e7024c2c841e7812615020f0c09304490446049811082eb024c0ba414f8126053a020c0411ea5057e04988190f1e164209dc31f066e44a2053c093014e0ada097d38b0eee1f3a072c2351819035ea5896c508a501ae39d815f02b5017e049869f0d3a1a6400182e905760afc36a86cf0dae0f74097806b03ea195c06f80e5063625cc21c813b03c20b4c01584d508ba116498a856f1b0a15fc007801f00be11141aa83cd07ca221c0e483490792))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc0004353806a23aa0a8c8050d220542199d4b118be1352195c2eb1d910be619a8359106101de5a48bbb18fe01dc64c42dd87c2079a157c05b010909f6163965d066e0c848c7425b8c7a513a12cc42904220964b5b8b9509a909669de8ee4840b544c6a041ddadb2006c0ec80030f861ef43e281dd006229443de87c303ba0764b6c801b0006091c4a641dd85d607ccb5a41d98b6a096400d81f92db2077400182470d421a6c10281d90f8a164c34687c10a5a56dc15283dd099a0cd43528c7b073e302a12cc2050b6a173a102c7bd0f8a4ffa0f7c88d074630720eec7c30f7a07cc30f86692d6e0db20ecc5b50f8a1a7c2968abf066a18720e1ccb909e632da0dbc71f0d4d05263d5816903b20f546e440cfa66606dc31f8069050a070c2af814906ea516c17082e3019e0d4c41841c380d2516c1718142836f188403487730e91052631f806928b60b8c317863f00d2516c17196b5050a0dd40a48275021e4ccc10f820f04be0b04022854906a2101a0a4c63f1b1d033e12f863f00d20a141ba821728b60b3c9998d8f02ca0c6c067930b0c420fb40a4938905be1524aea8a28829301a410a40cfa66601a4a2d80cf213e18fc17196b509624682067c63f00d20a141ba9333019e14cc347832b067a4912067d3330c7e01a41428375261502e601e857c813f00ec01c93ee813b4f0c0f94097902e09b2048c80f101235d202bc58f291500d6012851b0a5200d4175800905a6154c2b0855f0eda522c412820d00ae024427884d9112e2e1a048c2d3299e262c175808f044601c40488b7116ea2dec5b98b13101e015439b81590a8a0b8c599409189be309468f8bdb016a167403c8fd280e333d426f8b6280df01bc5b88b7516fa2c947c8847f07fe12c45f8406f89be309468f85f91a4d015e2f8858d001e1fc432584450c4e1b6a004c03505d6000c29485310a3614bc01280090d6e5704a8a84d50432084407481ef00de550c349809126fa16343f787e500ae4d74313899f088a142c174801112fe1b048be88df26a217043184057843216343f780912a86009410881ef043e0bac00180090c9a3ca4325945b08920044ada860705d21b0402b82dd09e2169202bc05700e20224276847112424872044cb7b16fa2ddc5b18507164901c603e84f512dd01be00480350d6e135473a8ac70bea17b4343806f06da19a2037c52f006a002473a86b709aa2b1c2f69585088a14a428d8025043214c410881ef2b820ab434393670d2a015c2fa88d52b8500d603780350b9d01be173803505a6002422986bb0fea335c00d85290a36009403780250a3614a4004803505a6335c22987f50fd21fc403886bd0d7654542978573011201642c6848f001e005c222938f0c4e025638c95d68113006c01640719e52192c02c800f0b1a0e62037c5672b6a5a3c6e49431091d00d629480250012154c2b0855f0eda01bc044940d297220043f48453195600d404b8cfd1a4635045ef8d2d056a5a541d4842302b21cdca3e8095116a01c4149888914f24f2c62c409789ba349c68e8bdb19ea34941ff873704560ea4067408980de1db42af85610aa6002411180892a2a025c04e837116f62c4c5b98b6310160ea421188b91262195204ec4f719fa31646a08bdf1a5a30b4204950f0752108c06681590385025e27884ef06e102263b6855f0ac2154c3fd883716e213741b8406f8a5214c401281f4808f162c57a8588806b13bc26c8d4b1aaa2f9c6ab86811a0900c64d28521070d00be48392f6804b00940179459000900960178031008e14bc2988529004a0d6419a8005268a17b401a883116be025c46b4035a99e3b240bb4031808e00bc06485e5000900be07d8004804b03d404f8994800b00242988529268a146c2f68005004a2b8c76c87f1029100962988529000a226c9a285ed26fe00242f985ef2aee031426882d3299e14c4746889b0a5e00242b0855f07ea09142ec876d00de130c3f380250ef60d62012c3cb0a6e0cd41be839108de2d7a002ce490a5214bc3e793450be617bc2f6851b0a5214c42979577008e002400280a526fe18d424681dd2a86038400d82e70172135410b81b70fea1fa4037940d18be56d48be87811cb2009437889c6800b4d142f9851b0a52011c0048005139216246d287e519ae50341694005806a4d14304851b0a5214c4297957700120014044802f20fa00c48438205200d00be0448907005e0a64887402f81120ae414c802f2392474c8e791c32312461c8df843302121b7c319809d04b6170a002c035268a182428d85290a6214bcabb8009000a096413e91cb08e646f213ec51b0a5255dc3804259a0fa1c3c8024005800a00c412c90070942400a12cc205210e128483d420580721b7c1a18205210641d42258430840b0d0c36f932d1cba24a2018cfed09423faa002c8df05f2154401880050dbe194c39840058d060b1c36f80050e621182002c00508e612848ad4005a2aa001488640b9a68a17b400480a5091a28e45384035a68a182428d8e490a5214c429795770172473401a92f2811302242ce86ae8113107469c40098a5e149429886f5001214a472493450c12022419980b883970b84a5895d6817302e40e591ad255e0a6482b41cb839645a488982991fe1072e0e591d110ca402a0e5c0390ca64bdc14c9084817342348ec829925f5) (ReplayFast.packedGroup 6 0x17c00e8129019e1a7c15d81bb2d76062433c84c1085506ee00e800905ca04a20dbc42504a5062617483b28253033c2e786d515aa033c2e7869f09120ba402f803505c61b5c15f82bb0d320b4c2c380030012094c13c846704aa2ae41b5893d0bba1e6c2bf86c1099102ce68180b307fe04a2067c2eb000f00d4003409b91ba06243f585728043012401188172c9a22943e7826d0f221554294805305be026ca8a8d7b004218fc16782c11b4a3e3c14285c50a5a0d6417f9425019e235c3734021aa2a1fec010409b882a06ea010d0f100a63e3c01085c528da0d64153404980925ad4b5b8a4d0e8618fc1ee825905de0aec15f8315173101260018247036d008e00196fd0046026c00e85d280475bf4205871f0092008c04d44158216216a205c0030b76017c20b421985621afa08cc219041a044408c835680131b5400443db8ac216f21d9c5b9072b13c415e40098522158435b86d705760b8c34f805f032a0ba400d83950ab65aec233838b1572095420a82ad076e15fc2c184bb00110e5600d83af04aa09e6b5d86c10cda16f41d9425584fe01941994205840a2dea0e3c425038d07f640f81fc8487090c28481df27ad07b606380bf0815064e11a8ae700a9033e06783da801b003400b8279090503be2258ea7011e1584077844b08de0bbca8a8b8281df3a9c22594592d32007423782550d6e5d3474380ef08e20e52077c2550d6e135410c8ea7003a11bca8a87b52e9a39d44cc844b011e064c0cb945928c217542fa80ef0af207b447484550ab503be753801d01de0b0212acea70896023c0cb846104aa12e4171960e88c33a9c077801d08c111c627d873e88df11bcb4c82e908960e0c9de85ce81df3a9c22594592d32034c077446f95aa3a9a230c6e912d243c2225cea715a63a9c07d8ea7003a112c07796988897006ca18867308a60b842d6945e889352c418e444580061dac21d4441888213ec27e8bee88832c6c27c8b18836b06d4aac443781661384681812907fe2faa189ca55062510ce0018afe868b18f4a0d407580360d142a580750acd0d1617587f52972028a19ccabf0a5a1dea14dc29b052e0a547ea41cd8c220d12072caaf1f99004e00981cd01c90cb6396878a823b19d4220406780960472020c32d00820ce4033422984522b72218c9db2546124c94d41f1a77a090c0d9876703be07c2104c11f041110a67e088ef2899105e38f93670a02184a188c65f1a890bf62d394df07fe52ba0f5c0030cf907965c581c10621077e15f81eb0296077c09f82fd03ca159c33b877d07134d7416941e5818a077c09f81e50acd0bf61c481eb83d6031417489430b9d077e28f80bf000604fc2aa814b03be0bf41e341e583ca07ac3be85d90b9d102611c8b7688075cfca0a96ef0f26262a1f1c5610f750f46a80946082b7056cac58331019508f611e8526873314c41ab4093842e024a1bcc4f1106d008600780208123204c04840978e3e025a19dc00d0b450c8e01e83e2864308d4201430b8a0a1cf2143c505110d013610c804c83f70e6c0fd42278c420f4209ac135270106d60b184368337000c1854191800606d20c4c31b148505860228190827b006c09e40d9934a2534046c30506f1019e191833b22090106341808d06420cb200ec0410336064c0cb8061271620a4174801d00360be2030c99f003a01040cd819306b20074020819b0006019c34c869d02c2064c19a80d90312089c030416187322862030c69d0d32006c6c4871b00060e844be8b4906fe259c32e806101a605849c789b90bee251c15d8ac2844f0b8c033c0410036089c15d82ef0aae019a113c01d0082066c0c9833501b2006c177951506b2006c17c88d70aca0e820b0c3992829036615f899f0082064c0cd868f003636240b8801d1342236451282270cfe3e0c49d927509564332020c035011e29d417382eb15ae230400e80d9050e01040b04287866a0d641cf89a51b99036604782e115ae230400e816100c20a1c06c88210f710f4e27787e0803b0abc0b084090ac6102438b855702161584295819303363db429780d300c219cc15d825f01460b8c174827f03ea006c31283d32a120c6c3cc86c111d228fc00e829713791026030867304be023c17582e128be09fc2fa883b14c50f4e2fe86ef12cd045e17587e2801717441e982eb001613b408b4009801214f2005c3d30006174416980e10812164c0d98449090e002c22987f10a2a031420b400b88121744169859307a6038422484870366183c120800b08621e3c76585150a9e17ec21444318ba20b4c2c9840907a6038422482410366002c24382eb08625ab421944318b261744169840907a6038422484310889112646887f128a5111612081b300160b4c24384339116031449f44318b422af2214c9f5082f090420b8af087a710242e882d30b26173c214878f0d6e538c218848500061ca40af869f07a510c640c869f0f8d10a627a85a109da2df220ec70702160722204c4ed09ea13cc2ca8b7505d634d2203d7412e8d06c60d8830512b10f4e1e987b48013002416940a385a6114c2e74021803e028c010439daa3e29a45dd839d17e50fd611c823317a90fb641088cc87c30ac4160439981ee1f8a1c8cd3f1f5234021bac3751f920afc8248387895240fa1bac6d5142d0dc6a2d96c50db50cbe3a384828003)) (q (ReplayFast.packedGroup 6 0x78469f41838162047c0cf857081a758ac046c3a11316000c17596ef0706017c5b180d3080618840c1824719f62ab4046844928c21fbc9ff965503ee34020c1c5610bd6188c1758aad2a2a107455c955081a70bac02f8b6313165bbc1d0801d01a629dc27a8cfa81a700744cc893319a20bac5b18163070631440c180cd1a021e1c0698a93057a306413e81a10d6223e4118856119f5034e00e899928c224cc1758d8901a6517c2fa949e80bf091c4c5801b00be0e9c27a8d3c811b00740b189332b6202344cc810b0639091e2b0898a80bf0e9c5bd401d8daa09d401a80ef0d3e0bac174801d0576017c12382bd0cda09e200ec007003a050211ec527047a102213ec22d0472306213cc2750d6e0ab473a4027804e4b6c23c8e6884eb007455c800704bb00d40e4425b8aa634c212bc4410f05092e1c7953a849309f412e868f067a0c9c8c642278abe0b4a0ffcb63074a2c4a0fbc82b1831079645086ac83c333ec5bb8d3d1916599469541c18f52011a0ddc2eb0299066607e843906f6117208ec7a90239065e00d81f70e21062600593f6805b006c0168c6a82eb0bacb0b825682bf057c29e4169945631ea04cc327013105963e7852d06ad057e2aa8d9682bb1fa433d8c5f0c860bb209bcff505c225fa099c1df277904a63e88dc9070103fe1b58425084e2b7a076c3df06a102a6003881f088a4d7204fd0d313421b54099409d810612bc14d8a5880d31dfc17481ff277a01a401082f881370c8c132408583be5752034c02100d20eec17481ff1e02173a034c77f05ce0ba49de883100d2357c411808502f64e2c388820f05be516c0b9809a810b044c6af81e52baa001c0e082c080d31dfc985404d809a016c341833f1fb5016e19e83412019013616382f506863ff2025c017001e022a023c61713a900a604f910a80431dcc3d980210cc61dccb9f852b0a6607d4023804b271a1474571802901da29ea014c6210cc617ec33587732e7e14ac2998e8d0a3a00a4396804d0ace323c0a1404d8c761bfc1ec8142808f14ac023404b8cc617ec2fb852b0cd6188451d80478a66226a010c6630c721dccb9f852b0c7e18ec335852f0096147453d808500b61b64010842f008e570473a84512a2a0134523856707ca3dcc03482bd0b4a531a034c8ff19da13ec2dc40478ee6021436a973f008e4cc49c682c0808f021436a852b0a5e1ba4025808500421b6415c82d30ee6198c53d851d0a561304023809c80971dcc0a1872d0ee6198c2fd973f0bee14ac33586210db2057c01080a903750086331863f03c1007e0b283d4803308cc067400981fe007c00c8008803f17bc02580ed0042007c18b40218c3e04dc0ae82e30041006630f82e10bde012cb2681370252006430f80ed14d606641294019a666187c16782c1009618fc46a80ed003e0b140a795f70f9d00262f7804b0c3e593409b81290f9e17b431f80ed28b64f7c00b801900d20adc18b837d058200242b7878f09ca006c37940098c3e04dc2f7804b28b617b400b82b70582593409487cf01fa0022094c63f01da0b7c40e945b27be15bc00c8069084a53a207fc0ff06a204a416f83ad27bd04a607f835126660d5c076861f0f9e012c2f6812900120b3c160813d008a16fc2da81b68013002400b84e5293d04a631f82e11d7e04a207fc04b0e5617bc076801f06260c5c07f917c8253006c19c40ff8c3e2b0200fc61f0022007c00c945b04ea0b8406482c08097187c2f6863f02a61e444cd81428043050c1708020802b012c31f86d5002a0b8c9ef80ff158245f207fc04b0c7e1b5400a86d105d2206417180ff27be516c0b4801902a603b417f8129026e0df2094c373079605d40cc878f09c503fe02582e327be000c209401580060054a1c86b30251012e175819728b20e0c36880030a1e5cfc40c864d01da0ba402586fd0a5e1884113866b0c8e23fc3c8857704961cb4508888d09f603fcb3b88348097012c36882eb0006143cb9f86d505d203b40cb9459031220640a9826d0f9e04dcabb8f8f0a5a4dfc12486070b6a096427684f100fe2c6212cd6cb13e5092618f83c2832f012c36a8197043f55dc0e4419781da20641758d890e36023c157803f032e054c13686e480e7155c28b404b809601cc0f0c05b0d8904a6001850103c101ce2b5973f0daa1f3c40c826d00960bac29481c91b12123c50a404b84921b5402585290f9d012e12486d1000612fcb9f86d510320964136804b04e22852025c04b04921b5409b82590da2000c25f8073043e13544368a1480e716d4a94404b84921b544f5881904da096417581292df6012c2eb81b680971b543688003097e092412c881904da27ac09496fb04b618f417594590daa14b402582e900060f2c1e48357060e01ccb1982c0825306642ab863d0b7604a4ab142719b022b1c1aa425984921b543e742498da2000c25f973f03122064113862104e2057c31e80a90e5a1b44b9f800304e218f431081bb899e18541694015802a50e20c4c5f70bfa17bc22c8f6e82fb1bac9bf84308253006412440cf819a05f2004c2ef28b65b143da4007800e0ba436a8129019e06ec00e805f05c652c415f800904b2062426482a705c9062607782bb057e1a7c0c48a030cda09e4153c55f0a560ce213cd5c113b1096609485310a5e157c3bd4247857a01c4336806e8377) (q (ReplayFast.packedGroup 6 0x336010801d0d6902ae0b181b51525017e5be84f51a7d002e055800a8027077c374400b80be002c0098cfd019a006c5ef83a50499033603080130482031457440ab85ce017e2e780138026350c2da80131a86206ca0680cd16f1004e02f8cfd01a6004c05540d38b6e03345bc806101b2047c06289b0819b157c6a0805f19fa15845ef80d3019a03ca06cc05f19fa15845ef800b1a6a32846a187850abe16dc1228d410b36036464687032e0903660a594f119c20fcc16340cd846a015445c885300f2515a059c22f1f2210a41ff84a50885002e005855f016633f400580cd1a863284616878f01b22f7c2a98d2d1a8203541968c8c819b036400585531a5a16a4066855f01da07c467e40ed97be35044018159075208241ae40cd819a03662b0800a819b02cc67e801317bd02ce005805f8abe0332005c00b09ea34ea005cb7905ce33f402f8d432972002a02fcb7900362f7c00981b30b620482005cd3b0b5e1e3c1738cfd11e6017c00582a4802708d4404879f08320ad421088bd120230b40598c2d01b23e4420c879f092a08d440482b5084222d445388b91262228447388530aa616a4696855f1a820354a9b85030026550c180903319c1036611a88090f3e106415a8421117a22cc61680d91a6a1264a2640d981b208d405888090f3e106415a8421116e246c45a8889185a12c453080b52a9a2de4670806105c231ac62c8d2305960a8c33640d9846a20243cf8419056a108445e8901185a02ce1188d3a813b52c471689ee80670eb422e401f80c201641708033003e001c160809d0f4a00d405985eb0bda2354140938f06d6005c15b83e90fe2135446940b38f4a001c0018a6d04e9027600f809d000e0184552409d803e0bac1e2401f80660b9c0308dc900b204d4001801f0bd617d404e80210c7e18f431c835906fe295405982bb27b20fac3f2874108a601841758436816700cc04e8021003e17ac2fa800300c2372431f837f14aa18f4b17835905820acc4b1409d814e007c04e82c10c861e94229803511a5027600f806105c20b9c6e48059026a0aec05387a50c8600d407781410166077404e40b388a6018417580b3057a093c1f2830508b9007e03082eb01b20abc00f8061000603640a4803305c2016416080ed02ba0ab41af868903490ab6392897a834b000c1af94cd0d0a104452a415d80c201643158a0d21e103b6160801f00c2000c06c814900660b8402c802114aa03b4a66835f02ba188c1ac82eb06da14b42c2895682bb018416082b306b2000c6e4962f12c5036600f806105c20b9c6e48059026a0bac3d288d505024e3c4e7826b002e036416082db0cde52542e488af0ef202ce059814081b30bacb5a815d0145007e019806105c20b9c6e48059026a000c06c82bb0aba506c0d28ff502820a0415e8035003d0696a0d83e5060a0a047fa40d980660184170805900060694a66835f01b20a043978eb281b30b9c0308dc900360364869862912f50696160806105c206942f682b7002e4e3c7fa82e105823ba431190f0834b018417082c11dd200cc173800313560ab446a89cf034a2612156c2eb0cca029e0308ff48067018417082eb0bee17bc1728309050200cc3328ff4806717dc03082e105ca0c2414082ad00b233742f785fd1b9204d417580030e2a0d4401986f914fe029c157d6b51fe9029e03082e105ce372417582c1014e3ba412782ae85cb0ab4030805919ba17bc2fe85f705c20b9c6e4813500360bac00180070582029c77482b7049e1f5c00b938f110223dc157c695092d0ab6030805919ba17f42fb82e105ce372400d82ad000e0b0415b8017271e22042fb806105c217f402c8cdd055a001c1608dc9014e093c77485ef026a000c47b85ef0bee22fa156d65b0dde5a2a126d6ed0549027ea58844a803f007c1758143013e007c326801b05d60b9c05e80c501860cbc13386dd0c42002427784ed0abe3444adb8d7317de2024688807f074a1f6a04fc01f00c20bac6e481730c7e23544e78101049a344400d82eb013e13bc27683a517dd007e156844b0e8e0cecae780610f4a05cc00f8dc8855b01844cb801b05d60b9c1e940fba59211ec82f40f788ee11d4253908280c300d400d93cf15a6018407d80f70aea434a153c39314090a6e0ef845684fb0b441588536848f00d494c827d0956091a13ed29909524aba123c2bf21b906d60da8183003a0bac16986b72e1e079402190d2836b045c0da86ed047e04fc17585ca836b1bb412382eb04fa0b8c0da945f0bee1c6c18b427d8dda091c175827d02c61c6c1e8427d85d225f213cc1e505a509d646982c0848f1bb409f8359004214ac3339672845b00847b78c48841700744cc41f7803a4d720f2c03f0655070600e838883070baca4c41798cda54642de414fa6b6070443785e7121903360fb82e716f203346a18ca1185a4ef416f80b5070631640558ca1185a08b403c80191086214ca2b80f2819b350469a82e716f2200c0a78c2d0ac20b7c9de8bdf18b20e0c1198079019a32e41d68c8d0e0655e4079c5531a590336066840f00f208cc0ab82692a4e228c42b8847041605e40c180f2829f35041738b79045a091c0a78c8d08d237545ef82df19723164206815704d2549c06681e4829f2544055c56117bd024e04980ab029d091e0d18d3503ef0944414889883c3) (ReplayFast.packedGroup 6 0x8d404884231172214c0ba8c13079201fc1eb8305137e363413387db147a19741fc402d81760bac0dd809709b2304c002801b1a0a346460f802d01c2134c20085c718fe0ae405140bb89de0142051c3e70cda0c1456483c8812f0184066847b048d014602886910175014606880a3012e0144002838300362f8c081855f1a8a16a42a9940d1a621fa408840bb80a2157c26e80a300a200141c18061003602ec6358a7917b6349462a82350cb2302a05dc0d101460144002838300360bac05885a90aa650343f287e901765a54060858d033e0bf46558c2f1756309c088c453088e064a060c01b000a0b9c1758143000e018428e851f0ef6575a05dc00505ce06cc06080bb0872043e001899281af080c15e40d1812e035c0818691014600141c1801b05d613745ed8d1f046a166c3c280b311c232ac64280c501a1040e26e8d2681af040c34880d68207014404b855f000a0b9c0168103088e028c1c1801b17c635140c9825a81af01442af805105d600140a182e7005a040c002800700c2072a051c09700a20014173801b05d62f4468084dd0d22201467a802d0162035c0878c1902d2169c115946919a2157c0518143022202bc9bf875f079104462af800505ce001c17585a90e8a4bda087c00505ce031401640d7800a014417384dd19ea00b4062800500a20b9c26e8cf5005a02c404b8d010d22006c5e8824f000e30642d3822b02a23344051847d01ae33e40de8225021e16a48b2410f800a006c08785972ba9035e0d1944d28d60752051c00500c2001c1758cd7260252c41e295d6812f52e4028c2d300a2018457884f301ae00141c1801b05ce56dc67d9691116a229c45e885f18562f7400380a30636048c36983c10e8e044404b871f1a66081c7b28cdf0aaa164c9ba8caf05e2114c08581288223018402884f3000a006c17380a306361b4c5788c2b17ba048c1708c570d52035c1c195b719f65a4445d891d116a222445e885f102634fc2aa8d2b02b219c42d284b103f65414365820105260b32051c4f300a2028a06bcc2b05ce33ec1fd80a3803e322a03ac6cf040d014600180bd0186001417396a10706190402888b9114213cc05880a700ea028c1708c570d5210e406b81b9037a116c08140a3814e13cc69580a305c2315a051c6a90c820bac56c800505ce5a841c180511172228411a84f30162001c15c8439033e0bf469f80a30386035ca0b96e50f221b3c45286d281af0bac56c800505ce5a841c1864100a222f442f823509e6001c0308cdf2d2e0fc425680cd28920a648d6407582ce0dec1708d2b196e028c62b400585ce01d4088803500c2265c175801b09de00142768bef2d5e0b4c06b807f0c3e40fc25488fa82230bac00d82e700ea13bc00284ed17de0e9468840d785d6014c4c18a6c81a3018402c8dc90269029e03080c515e1028e134824a80eb001417580751a22029c06b82eb000a002c40980c515b21904058801b09e6028c645851103a6034434781a30342164caea8d3319be0454aa140a385d6001416980610506028c0d582bf0f4a3fd40108a4d02861de4136937e81af0bac68883a50c81029e00282eb001601d406280a71a22204c56c8641016201841d28f4b117a217c27985a501ae5a5c06881db2aee04dc645811f08a9035e17580050016204c0628ad90c8202c42d280d1147d029e27996f280eb0014030807504822ba203ac11105d6029c0a180d700ea00d409081dd21a50486030808280eb01846e481210b260bac0a1800500c2006c03a95b50f4a3fd2090c5931341035e05382eb0286018400f8a030281029e0888061014e1e9406b801f14062faa06bc0a70222155403087a505d63fd45268b952ac618f40a58097002e123cb8640a781ae0444170800505d6048438f88170292029c051814b85d6014c001841f194e434a0a4d3df08c5048606b82e102420954113412180c2007c501828e81af044403082e100b23724175874702e6035c70880098dba008400440d78e460bc40b982eb000a002c00d812104d6280c2aa80d71a7e2f8c6488c311a0234c440885fe81af006c5018267000a0bac0058805029222240a581890a22315c34793cb032e035c690414b99f630645e881692b99052600d95b705d623e445a87b119f608c460c412180360014adb82eb057a344413382eb000a002c4098423117a22d4480812105d6049600584f31a7d048617580050016048466f8231181d0486453878720661b845fb41118036007c373409f80c2027c23a953e813f01840ce400582420b84088855f05d6050c0028025013d00162af82e10222048412f80c3017a066415f82e70f4a006c4c58125109625a4030800513ad04962af82eb0286002c09082bf00360b9c4c580610d1600142538aba8243044403089cf11aa17d4173855f00360bac00f89a51bc252e4531898482230184175814d1fe903b60888084811f018404740cd806a413406684a920ad033625580cc8067109401940d9800e0b04049c2cf07160bbc1d68425084e0b6462f8092819b0afc7e54015819a0ba400a40cd804203b200ac0cd0b6a03b400a801d0ad602343ba973f103209b40a980d9019a164c05882eb05a64dfc10d80f30aae049445e885f1f525a5a079ccfb09ea2d8a076c0cd0b6a20640e040d98b760332069c5d303f10336066801d0f9d)))) (q (q (ReplayFast.packedGroup 6 0xb4c0f28333045a025203bc13f047e53c2030c153111a01840f74063803a01ea02cc05902fa058202cc1610abe016400e871c80b3007402c807702c205bc2b080a3048a15840b78035000e021c077899700c64c642db89ca81470e7427e8150810f007430f973f0d4501ee15d86bf026901de0b0855f00ee016401a801d000e13bc03d96170ac20e7404383451435021e003835280f713bc00e84f1017501de02c85610abe007403d855300ed01ee09084fd18fd01de03d807702ea13f4602407b977613f408a407796920c8453488b91262021c053807b00ed021e27e826f0231016600e80a300b215840d081d51406007400580871a022f4451588050aa6157c67b88c719fe252c4954087803a002c3468813010e149c6188be30aa603546984087810e157c5f040878aa6157c69785ff185d016600e800b0d1a067c09881251026084c10285550ac6088c1cd805909fe30ac3848d2a80b3016404380c28147058400e800b0d1a05bc0d080a301eb13dc07a40a38ac213dc07080a313fa036a0b7c1f1003a001c41085590aca09145318a351fbe063c0e983ed02de5c5a0f8c01d03af080c117800a831f00743b48540830f0afc4d0417d84a2001c414938a82db09ec09a410d959a04320b0c01d034904c63a680f481cb00d48d240e3a2fa4f7a035c06b015714ac841406d875e02aa017c02f01ca12c483140178a6225c4174801705c604c429681df00da147c00a877f2e7e135c298867707920d1c6c680e3041a083c14383810fde16340b080cd02cf0e540b34161833205f2098c0170c7e077c0a5938e825f2f8c094c07901c1005e00b84d70a6207242af889d063a0b4a00bc53112e2135c29881c900da299400b87110429005e26b85310392299431f806d05d204bc2b3812903e2005c162816d050904be26b8531039218fc174831b14ca005403680210aa60b8c08582811d6604bc0cc83ab06e904be47f898b147d038e2b3852d291501b626b8531032a061c0c781c90c7e0a44233831d089203ac20e806d2646038c3a8935502620b72082c13f02c100be25580e4801f075c40d87cd0f1a00bc247800f293a4dfc650894306ee1f3c4c08ab0805f1f3c2978975293a1f3c650881b0f2e04144ab802106ee005435593bd084a2ffc09781cf073e00ba118c2d70269018611c806081730eb416f827e805302e41918028845f0de426e80d0845736b412c80f38532241a06cc4f109de029a002c00501b1024e002809281a7001407940038006034a02fc00500bd089e002829a83c300140f04225800a13a2111c00504ad084e002823c83ff00140ff4209800614e2102c0050409081e002840683fb000c0fe4203800a1fea0dbc005036d012600280488047001401140678006019a0f7c00503dd0226002808880df00140374071800a01c2100c005063105ae002816a830b00140c241fb8006143a0fcc0030a9107c60028a9a83bb000c2cf4177800a05da0edc0050a8d0756002822283a7000c10941cb800a24b20e1c00509c906fe00286c0837b001428c4131800604c20ddc00315f106e6002841a836b001411b41ab800627220d2c0050b9d068e00187d8834300145af419f800a20c20cec00515c906660028758832f001455b4193800a21820c4c00508ad05d60028aca82e700149fd4169800a28ba0b3c0050b710596001843a82bb00142484159800a51b20a9c005074505460029656829700146d24149800a2c2a09cc0051da504de0028f8e819300140644135800a0bba094c00504a5048e0028b1a8243001459e411f800a2cfa08cc005168504560028b0c8223001459d4103800a2cd2080c005171103f60028b8081f700145b240f7800a2e6a07ac00516c503860028b7c81b7001458940d1800a2dc2062c0051665030e0028b76817b00145c840bb800a2daa053c005168d028e0028b7a813f001459c4097800a2d5203ac005174501860028b2c80b300145924051800a2e7a016c0051741007e0028b36803700145b44009964e001600480a70012031401a800904820014003806102021ba487880db13a5002600f87b30012000c00d800505ce007c1e483cb000e018406180bd0572264c21c80512bae5aec185802d095a40742d781bf0e5a0462028c2e1001252c403a401f80b2007a016c02d05d62a2200fc005003e0ec4004800701fa03d40288283102e233c2b6872102c90146002801f0762002404b932300a20ae41708061000e575c173802d05d612b45448cb50e09007e173802d000a001c03082eb05c2016404b94b12d760aac00f8207142613cc051401f800a006c00f4097801201d6012809e80b31dfc002405180c25aec01a9323013d002600280090efe02ea00fc2e72945002600f800905ce01440168097014613e4509400981a2205c02c82e705c20014003801b003e0f0400486cf2c9a229417f878d0d9a0b02004c06101a2001400d82e7003e0f043a38dc905d60e043d28009006a027a02cc06100b2001400393e500ea034600280bb85ce02ea04fc0ef00a100b6a5c82e7049e0014016890f013e02ee00f85b2813f00b40dd809e80a30bac028409f804a027a028c0510015027e17580bb00160014003806101ee027c25680fa818300d487840a385d605d409c402d81760bac00580bb0376025c016855f000a0e0c175801b1416) (q (ReplayFast.packedGroup 6 0xb0200bc0350db200f4000801d002e1ba40138f6f2e7e00540008d8104e20d542bf857b00ce079c0f9836f059100f6174877f0796009c000801d058215e405780a90bd20f2200dc01b01a5009e00e933100020b0200ac001003a00540218ad521a60ba40c18117011a009c00dc4ed09e2006a013c117011a13b40c18117011a0e9c27880f6802b022c0c182d30d6e245c02e84d4800300040c182d303ca0006000957705d2009c000803d0efe5cfc00b8021002a0b4c9c680470ac200741e583c906ae0c140b38430808f009c110402b80b63f6a013c027000200f43bf973f002e008400a82e907960f243bd83572b4a0c1c1b781e7120600ac0b38eef061e07e2015c01d0ca210c2013c0010db200f400a801d00f604dc0a582b905c60dc42b082e900f600ac00e8af3019a009ca5f402b80f61dfc7b7801700420d5c1d7860507b601cc29e4027804e0a2c25480e4804f12a4903400983be3fa40244001802a00f40008027004a03bc0158115104a0464b038125008e175c02b96bb05d2002202bc1c30d71002601e8025002a007400480bf03c606e4043400981ae0022023c11501d2533c4a18057001100ae00e81c105a6017c40f88272a2a0f241e58567038a027478b402795720ba401e820b0002005401381c105a6207cb5d83c90796159c2a6838112f2098418381f9037d009e0748825022a128c216814b014e533a000c02500e2037c052803d0056022400083af05d20054074816302ce0ae4412866d00da05e4023802680e3007401e80010c160224038831b02e204047ff809b10e221340718fe7024e417a071c03d00e204047f3906102e200041d780890056052c07180290d863ffc18d814f039a419408481070692148c92c4101807a00041d7802b029612a407140f3843a420a06fc0df007a0004038801d0c1600ac0a58089075e0ef418d82e9002a038c079809b10d621fc483828d023a0af41e68101093a166480d411d8cba12f41e68101093a11ac991901a82030ae411d40f3a00612747ff40e3803a1664aeb40df81be0a6406f801d01e64b3c24992ea81bf00f4015814b00020ebc00e8599087e575a04cc5352115022601e8001075e00ac0a585992d7501b600a803d05d200ac0df80e900c200041d783bd070602c4b7980d705c60ae4263844d07ce0bc4b748fa911fa32a45048364804f2ed4013406b819a0a641234001807a00ac1748015000215845794001807a0ba4036819500d6007416380cd048e11ec12380cd2d760a642f191ad235e0394000918e80db00f41748015076e159409f89fb00562bccb5d406b80d600f4297852b0ac2155c03682e9002a2bccb5282e9002a078427a808880d71ddc01ec03d00d6008400b87690132038c1ac81650cc2207c17180de81c7087c03540998da201ae04c803c808f113403e8200807b009408e82e9011a0474071801d03922ae4ac5815b11c60ae40d386750d860a5414b9061007a011c259806a81c7047417482e3004255dc0e48ab9011a23d447f8331002e038c08089a4823b007401281c9023a2994296818909350476012811d003a287a08ec2b9004a072455c852b005203f400e86c3066a048409e91a3233646648c1811d232d04f6361813d24fa053c932413d88ee5202090d27b234211b4a40410193da05aa07ec0fd006a40fa07ec0fd2092040409080eb00b212ac2498fc9208605741ac4121887a04f44d0410181fa41243128101208a03ac0909043027a127c7e44101820204f607e82bf2091040625a8fc881fb10f41c340fba77a0ba40d240b38532485a038c13d026101be4218841114222241b44009801201bc038400989e2136400480fd020202cc07d416b8ac2064c63d4049945a06ea018c383006100ee01d816b034900ee38f803b2c9a01220b5c71f007629aa024c1fb05f500ee003801d0091000601d800082c70074551415390c60392059c59d0165051e063814681531adc0544099803a07f201dc03b0131054600e8590802f007400b413f803a3a1a098c1df030904b69de8160824b007453b4121803a562208cc01d0db5045600e974c81d7001c0ec40e9803a274206fc63f03b9035618d8a52814f05ac22f40a387520a2204ac3a509d501ee01583c480ef0f8c015c56300561584036807703c608fc1d782d303b60d54075845d004a0054174838300f65cfc2d58557158e086a03dc2d302c2575cb5d807b099608aa03dc1612bae164c75383910a5612a43d48ae080ef04fc476856102c208fca1b82d305820b8c1f7402b831601dc2b082d3005601b40f484cb08ce078c11f807b004a05842ab8513010f08acaeb407b8ac209e2015c13f01be23b42b082d300da01ec6c0802a80f704fc32b80df00ee158411f85fd2e7e18640e08557021604b203bc0770a5201b203bc2e90786158416986b7027e01dc06f84d480ef058c2b082d300da07a407481f900da00540b1823f03b6158416981e901d2078c17480770b561e243d7830d1cea09c42fa973f0c06180203bc36b0f5d01b609f8561047e01dc0fa82f7113601ec03683b7010e031c16982e30d6e06b42b081611332068c01594b1124e4c52043c1b303ea0054746889b00425cfc7b7879d0c32079c2e0875102ee4c5410d407b80f61dfc40f8561038101ee17182e9078601dc17b81ad027e07d444d856102c2) (ReplayFast.packedGroup 6 0x3540858465078e1914004404b801e000c02c8531002707ac37440038a6614b401e87cf00a2029c01e80130006017402581b7017614b42988533011e00043a980191e2e0b54076811e80a30174001803d0026012c05d87110a5a14c4299808f00020b7c3a980191e2e09fc1da89f0809714b42af85da807b05840078058802703ec02e8003032e047c013808f022a3fd2001c5310a5a000c0038012800714cc296805d011e00040018059007a02a4029817b014e012c04081131e624f84158843506060b02025c08f0006016400c804b0c9d00f602e808f00060164299852d000227e401e804b8dc605ec373403d8f9e03f432780cb025d00e62c09632805703c4056847b00550016057856100fe02bc01e93bd011e00f402580a9000e422403480af0072001400780510d2201d2028c08f007a012c0548069015e00e427e800580a2022c11982df277a3754039838300ce055c134806f203e033c0588004809700e432d84f100a100f601c8069011e02bc00780a70036012c1d280fd079200f432d80e1019a0ffc1f9805b0362023201ec08f0072006c057804b074a03f41e48069046a003c04880a90fb6099c0388055007901c61d28235084622e442983d7017a13f40384055800e42246c68349019a1ea4845404b809e13f40454039811e02bc054865d0072422c02580fd000e42248048097014e006c1e482c300aa028c3d482468147013c00780c080ab0d6c40780fd014608d4492805510d622e443a889310a624c43b181810ec240e40aa873506d609dc80f40978cba02a4047804b01fa001c8448039211601a4057800f075a03343d482df01ae025c0558233005a2f1c08840d7809e030627e80568157197404b81572b3606043ea880b10a200fc016888904d2253a04bc04309fa025a025c0af0706012c20c80c109fa05a201cc0af007202ac0278383277a13f406040ab87060ea4025d3bd009500e632e80690636023c05480fd000e0d341a49089201203347f790390c2e00e4083826510e2213401c812b039e02aa034c08f015e003c054800100fe01a432e80df01ae422a06fc0cd067e402206bc059211214bc29590610966420a034c07f011e038c07e80af001e01a401ec03d09fa01d2034c08f019a0f2c000840107ee035c32d80df00d2023206bc00f00b2023c05480d72111038e0578383277a269206bc7a90f5a03ca056c0f10fed01fe03e807f009d02261c183b9075e006c7d480e3018634f41e78cb6810f02b455d405f8796047c26d877a80bb1584013401b8036012e02584ef01e9012e2b0855f00be022407b800b00fa003c02580870182035c40193430aa6017208fc75b014d047621381c681d70d44985800081d30cdc16340db869e092400040a5866a0d6400040698b6e090a027c0a509de036a000c04f0002002a031c08f01f9013e27b8001023d00c603480a8801f018c01880e9194216d42b080350dd204dc0cb80eb0042003c027800081d716d440d882f278e14f415086fa80c7158404740318d4203a40f8881b000e04b42b080310bb20844075871700c503ae003812d086606a46bf84d50216018a018c7bd0a5603ac01d8151006103a62da8ab5103603a4003812d00c6139c433835906a21f2c08b81132855040628e820881c3006432e8100816b0b0c0534019823a34fc00c856117c5006600c81710c5a047469f801907064ef200cc0e10466047469f800b025204840928ce3023a34fc0918019016a04cc2db8508816b047469f8251297500660948123024e32440708c3102fe215442282df18ba02d400c4125825204940918135024f002c1dd880d024d04d60928123025203841198139197a556c09a4139823a34fc070800b076a3514771825a826b324408e8d3f197a0bccb0595931a6215646a2412781c208cc00583bb075a351465e86592b35048e09480e10466047469f81230015049609480e10466047469f800b024303f409081239a02204c4f2825a824305c49e7411d81c213fc00540d9a0121b1c80540018002036208cc0010461045e000816c821b0004086411580020532002c0010009024e000809280170004005410980020812080c001062103de00083f48123000404840ef8002543a074c00103ad039600081bc81c7000456d40df8002051206bc0010e89034e00087b680a7000402940c98002585a060c0010fc102ee00083c4815f000409c40a98002050a053c001026902960008122811b0004677408b80022fca044c0010175021e0008d1680f700045e240738002318a028c00100a100b6000802c803f000400f40718002359a036c00118c1019e0008ccc80bf00045ea405d8002343202dc0011889015e0008bf48097000468c4049800235a2023c0011ae5010e0008cce807f0004632403d800235d2017c00100d204d2013c0010349004600081a5057e16d42b0803b14d62ad4a4e802f002200fc0228543004d00be53585b5293a2ad46508561007604dc06481970a86012c013c5db156a158401d93bd0492269410380fc802f005caeb401d9272030a00bc7a9002b2b740d782288003005400e80010181005600a801704ba2ae4017831d004d00be01a802703ee005c00a81c91572000400e881f104e03bc04690d2802f00d400b801500020074594802f05324e6a00bc0270002007400b80a90af2))) (q (ReplayFast.packedGroup 6 0x8401d801d001e0c6c1c18a03003203340e580030abe567c28882c6802300448d640298d2e003a010c00f06360f2c00ec00d001e0e0c00d80a70ac6158400280ef00c2108c45c8879003a091c14f836107f6099c10c8224803b00840054015801a5aec056804d002a0a4c1a09102802703fc16a82d70239003e006800115aa003c1dd8005075a0ee400582df003e004caeb80d90d8e1b240b9887d0339004e1dd800500160b7c00f86a9075a0ee41c18267264602e462f802900ca21dc26a88892796253c06840118d8e091a007c00d00020e0c00d8011003a003c3bb83b10076004c00c807f2012196c0218057005a41b40ab84fb2e6e214402387d3113e15641b3804905e202541ab84470a623a9a007c01d000a009c00595d7001e1a4400c401d814e0004049801d076219e4086401d814e00043ad8011004a00bc006826700360e0c0a48031076200ec991958b00165a4445c8879003900c6002802901de0e5a017c0a70eb6031c05f81df00220f24020805f021e0dac080401180ee00041d780a700220ae40174011800200c4b5d83bd000a002c0ca80a700360b041df82b105a20af41aa800f0022022403086fd03a25ae4617403180020ebc0538093005f15840864011801a575c1ab87cf0072004200ec00d00360e0c14e807f039604bcacf8679003900a6006800b053a002414f40218cb20422008c4a5132100360088007001a00a401080010022001c01a802e80230044019803d063600c2019c03300220034010c02101d500ce0008033006e004429d8072806f004400680da8067004400680ea802300340368029000200443bb877f06ae14b402295d7203a00cc01284b3006d00ce3bf8032808b00343bb83570a5a00ec1d883bb023e046426d8045044e0564245814b0a3e06ac13993c30509004601480050022012c15c802500a9012e000800d0066012c010897106ad00ce029852f000200341cc4011815200a4000809305820094006806d0022077c0a38f5906ae1cb402e8033017e077c0068041021e0402008c06b0052000404982c1004a00340a5801101721cb402e83c9022e059c397819a80ab0154010800d00da520403a8b2f00f22b8419484c480ab520401b403385be109421383ad0b9900460a58005057200040068357008a05640c880110142520454a80d305be00ca029c06d2bae0efc25b803680835b4405340298636000c0068f3d0052008414c8794806300040018030807b01b414b829901f900c60068041004201ba014c00d00da033419e83251fc1003601a803d015200f4006877f00a9003601e80bb007a00849da800d007a00841ac852d006202a401d802927c600640c3864e805300ec00d806d00fe033407e89b507fe0aa45d2400d860a00f418d802900da00c4054801b00760034029829500fe066451f4053819a1bdc07e400d81521d1c006877900420d6429681ed086a016416082d704c500f6033800100d200a416f80530bc601ac19f833d007901ae036806a80a701a4033802905be01c4000800700da5aec19e80f900a61bbc0c6827d02620b02038c001000e00a403683c106d65aec19e80f900a6044c77a808507c1014e036805280cf00a416f8069068e0d240338071077a001418d86790aae520404480370b26024c43d407180d2019c01482df06360d1c03d83c900360d241c1802905e219e40389481001606d42c980372d223ea413388b917ba0d8c65b407b8cf202ba038c95d1e1a057a033c06906360dac1d88067006d01a6017800300d100be03983590a5a01b403884a7010500a60148003005d00de01b828b016500de0368a30805f00dc05380ff00520004036807b004200bc0788385000a0b1c38682f480f700dc05380ff00520004036807b067a014e029829901cd01ee03696ba80f301b403c4029806e001c18d8349068e039400280a708320eb407f8031005101e6831828b243101d6036870a805301b406e809b10de22c448c80292d76575c0098015080a0f3408d9481029e177cb5e8a9880ab008402a403780ea000c053803100f601d41a5831b014e01b401b8281129201e203dc0a700ea00c41a5831b0e6601e6002948100e101d6052802100ea01a6036800100d21a3c19e814080eb0084039c07106361c9c033407180da021a037c13b14e501b602e808e80d30cc40744067800a520202dc30504d6085c1f24059859e0d64296843480a30b7c00f404f811e2f740618079074a03f201fc55f004d00f63bb80030d05007e00f803d09ee157c01f403d807a001462d401f807a027c2af8103003e13e4062403d8eaa00f400280c4807b13dc01e801f00fa002a01ec03d009e00f427984f70205013e00f803f89ea01b201ec03d0eaa0014005403d8ac200fc02787550cb2023c054803d0d224222027c00f009e006201fc00f014e4ef41dc83ad00a200fc0888c4f176602dc00c4051814e4ef41dc8051000e0c6c3aa808f015240248448005290203343d687a920c2026484140518eaa1974028405580060292029d111223e0a2c7f7405198b61964005404f8abe0012025c531017600840524017809e2f0c27f807a8027005cb5d40098cb205ca001c52d000600242988013020a065a009c1610dd1000e00481610a62004c0014009801e0164298804b0dd20114001855f0a6600042b085530e22) (q (ReplayFast.packedGroup 3 0x240064001800603ec2af803b00020064005801b00ba000c0b0804f000e1a4400840018abe017400d800300fe018c1d2838d011e033405a80150076113c00b800f0001001e00584ff03fd000e00380bb0005000602d8000803b0b0c04e8000802b0aa4000401386361b8a006c00d233d004600691a0801f0ac400f400395aa0074008800f0636000c295831b002a004c2e0401d804e250c008c00f003a004418d8003004214ac006802b02a50086006831b000607d4012889080230084006800b003a003c008802300320ff400d4021805201dc00ec00f06360074010803b003600b403f80cd02ea13f4064402d8036) (ReplayFast.packedGroup 1 0x300ba000401f80050026001a000c05d011e000c00080a9000a3fd4003898b054e4ef4028801d0acd001e00580a900c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38081 : (runProg 6 (evenMask 217) (s38081,get4 s38081 0) p38081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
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
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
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
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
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
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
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
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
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
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h40 h82 h84 h86 h88 h94 h100 h106 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3264,(R Z6755 u82 82),(R u1 Z3 1)⟩,⟨(R u15 Z732 15),Z4182,Z7339,(R u15 Z732 15)⟩,⟨Z1519,Z5110,Z1519,Z1519⟩,⟨(R u113 Z2536 113),Z6066,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z163,Z3521,Z6872,Z163⟩,⟨(R Z965 u84 84),Z4496,Z7658,(R Z965 u84 84)⟩,⟨(R u38 Z1879 38),Z5540,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2733 113),(R Z6203 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3762,Z7036,(R Z401 u104 104)⟩,⟨Z1259,Z4724,Z1259,Z1259⟩,⟨(R u40 Z2055 40),(R Z5716 u100 100),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2976,Z6454,Z2976,Z2976⟩⟩,⟨⟨(R Z590 u44 44),(R Z4010 u100 100),(R Z7187 u82 82),(R Z590 u44 44)⟩,⟨Z1393,Z4878,Z1393,Z1393⟩,⟨Z2330,Z5890,Z2330,Z2330⟩,⟨Z3119,Z6616,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3296 127),Z6777,(R u65 Z29 65)⟩,⟨(R u79 Z753 79),Z4352,Z7371,(R u79 Z753 79)⟩,⟨(R Z1630 u24 24),Z5146,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2569 113),Z6098,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3575,(R (R Z6906 u82 82) u94 94),(R u65 Z225 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z4542,(R Z7708 u94 94),(R (R u20 Z995 20) u24 24)⟩,⟨(R u38 Z1932 38),Z5584,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u86 Z2797 86),Z6236,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z462,Z3832,Z7066,Z462⟩,⟨Z1291,Z4756,Z1291,Z1291⟩,⟨(R u106 Z2167 106),(R Z5764 u100 100),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3004,Z6492,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z621 15),Z4048,(R Z7236 u82 82),(R u15 Z621 15)⟩,⟨(R u20 Z1409 20),Z4902,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u38 Z2362 38),(R Z5963 u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3182,Z6670,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3392,Z6820,(R u65 Z63 65)⟩,⟨(R u79 Z786 79),Z4398,Z7450,(R u79 Z786 79)⟩,⟨(R Z1736 u42 42),Z5187,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2632 113),Z6131,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z284,Z3620,Z6931,Z284⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4628,Z7745,(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u40 Z1984 40),Z5629,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2855,Z6278,Z2855,Z2855⟩⟩,⟨⟨Z499,Z3874,(R Z7124 u94 94),Z499⟩,⟨Z1307,Z4818,Z1307,Z1307⟩,⟨Z2203,(R Z5786 u100 100),Z2203,Z2203⟩,⟨(R u127 Z3045 127),Z6536,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z671,Z4098,(R Z7262 u82 82),Z671⟩,⟨(R Z1441 u84 84),(R Z4981 u100 100),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5998,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3215,Z6712,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3458,Z6845,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4452,Z7631,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1813 u100 100),Z5503,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2684,(R Z6170 u82 82),Z2684,Z2684⟩⟩,⟨⟨(R u79 Z335 79),Z3704,(R Z6991 u94 94),(R u79 Z335 79)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4692,Z7795,(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u40 Z2035 40),(R Z5669 u100 100),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u49 Z2921 49),Z6336,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z543 79),Z3942,Z7159,(R u79 Z543 79)⟩,⟨Z1357,Z4848,Z1357,Z1357⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5857,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R Z3096 u44 44),Z6567,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z704,Z4140,Z7297,Z704⟩,⟨Z1492,(R Z5019 u100 100),Z1492,Z1492⟩,⟨(R u49 Z2515 49),Z6031,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3244 63),Z6735,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3268 63),(R Z6761 u82 82),(R u1 Z12 1)⟩,⟨(R u15 Z737 15),Z4314,(R Z7345 u94 94),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5117 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z6072,Z2541,Z2541⟩⟩,⟨⟨(R Z189 u100 100),Z3536,Z6881,(R Z189 u100 100)⟩,⟨(R u20 Z972 20),Z4504,Z7682,(R u20 Z972 20)⟩,⟨(R Z1918 u102 102),(R Z5546 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2744 113),(R Z6212 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3767,(R (R Z7042 u82 82) u94 94),(R u1 Z415 1)⟩,⟨Z1265,Z4732,Z1265,Z1265⟩,⟨(R Z2104 u42 42),Z5738,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2988 u42 42),Z6460,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u108 Z600 108),Z4020,(R Z7198 u82 82),(R u108 Z600 108)⟩,⟨Z1397,Z4882,Z1397,Z1397⟩,⟨Z2342,Z5931,Z2342,Z2342⟩,⟨(R u63 Z3140 63),Z6622,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3300 127),(R Z6782 u94 94),(R u65 Z34 65)⟩,⟨Z758,Z4360,Z7386,Z758⟩,⟨(R Z1655 u94 94),(R Z5152 u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2575 113),(R Z6104 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3591,(R Z6913 u82 82),(R u65 Z233 65)⟩,⟨(R Z1044 u22 22),Z4550,(R Z7727 u94 94),(R Z1044 u22 22)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z5598 u100 100),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u63 Z2815 63),Z6246,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z483 u42 42),Z3849,Z7104,(R Z483 u42 42)⟩,⟨Z1295,Z4762,Z1295,Z1295⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5774 u100 100),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u106 Z3008 106),(R Z6500 u94 94),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z633 15),Z4064,(R (R Z7244 u82 82) u94 94),(R u15 Z633 15)⟩,⟨Z1413,Z4910,Z1413,Z1413⟩,⟨(R u106 Z2375 106),Z5968,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3195,Z6692,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3412,Z6827,(R u65 Z70 65)⟩,⟨(R u79 Z790 79),Z4408,Z7574,(R u79 Z790 79)⟩,⟨Z1770,Z5192,Z1770,Z1770⟩,⟨(R u113 Z2636 113),Z6140,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3637,Z6972,(R Z295 u102 102)⟩,⟨(R Z1150 u24 24),Z4638,Z7763,(R Z1150 u24 24)⟩,⟨Z2015,Z5647,Z2015,Z2015⟩,⟨(R u40 Z2873 40),Z6283,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u106 Z503 106),Z3878,Z7129,(R u106 Z503 106)⟩,⟨Z1318,Z4824,Z1318,Z1318⟩,⟨(R u108 Z2217 108),Z5824,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3056 127),Z6546,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z682,Z4108,(R Z7279 u82 82),Z682⟩,⟨(R Z1445 u84 84),Z4990,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6013,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3225 u94 94),Z6719,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3467,Z6850,(R u65 Z128 65)⟩,⟨(R u20 Z922 20),Z4460,(R Z7639 u94 94),(R u20 Z922 20)⟩,⟨(R u40 Z1819 40),Z5510,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6182 u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z344 79),Z3722,Z6999,(R u79 Z344 79)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4700,Z7814,(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u40 Z2039 40),Z5698,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2940 113),Z6402,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3978,Z7170,(R u79 Z555 79)⟩,⟨Z1366,Z4855,Z1366,Z1366⟩,⟨Z2295,Z5861,Z2295,Z2295⟩,⟨(R u108 Z3105 108),Z6579,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z712,(R Z4150 u100 100),Z7305,Z712⟩,⟨(R Z1496 u94 94),Z5042,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2524 49),(R Z6036 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3250 127),Z6739,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3272 63),Z6766,(R u65 Z21 65)⟩,⟨(R u79 Z744 79),Z4324,(R Z7352 u94 94),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5134,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2545 49),Z6087,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3543,Z6885,(R (R Z193 u84 84) u100 100)⟩,⟨(R u20 Z979 20),Z4512,Z7687,(R u20 Z979 20)⟩,⟨Z1923,(R Z5550 u100 100),Z1923,Z1923⟩,⟨(R u38 Z2767 38),(R Z6223 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3774,(R Z7050 u82 82),(R u65 Z437 65)⟩,⟨Z1282,Z4740,Z1282,Z1282⟩,⟨(R u106 Z2110 106),Z5747,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2992,Z6478,Z2992,Z2992⟩⟩,⟨⟨Z605,Z4032,(R Z7217 u82 82),Z605⟩,⟨Z1401,Z4892,Z1401,Z1401⟩,⟨Z2347,Z5954,Z2347,Z2347⟩,⟨(R u127 Z3154 127),Z6627,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3320,Z6790,(R u1 Z38 1)⟩,⟨(R u15 Z762 15),Z4368,Z7395,(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5156 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2596 49),Z6112,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z247,Z3602,Z6917,Z247⟩,⟨(R u86 Z1051 86),(R Z4572 u100 100),(R Z7731 u94 94),(R u86 Z1051 86)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z5607,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨Z2829,Z6254,Z2829,Z2829⟩⟩,⟨⟨Z488,Z3860,Z7114,Z488⟩,⟨Z1299,Z4767,Z1299,Z1299⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5778 u100 100),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3013,(R Z6518 u94 94),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z647 79),Z4072,(R Z7248 u82 82),(R u79 Z647 79)⟩,⟨Z1424,Z4920,Z1424,Z1424⟩,⟨(R u106 Z2381 106),Z5984,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3199,Z6698,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3432,(R Z6831 u94 94),(R u1 Z91 1)⟩,⟨(R u79 Z794 79),Z4420,(R Z7584 u94 94),(R u79 Z794 79)⟩,⟨Z1786,(R Z5454 u100 100),Z1786,Z1786⟩,⟨(R u20 Z2656 20),Z6158,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R u15 Z314 15),Z3644,Z6979,(R u15 Z314 15)⟩,⟨(R u88 Z1158 88),Z4674,Z7767,(R u88 Z1158 88)⟩,⟨(R Z2025 u104 104),(R Z5653 u100 100),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u88 Z2892 88),Z6290,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z512,Z3882,Z7135,Z512⟩,⟨(R (R Z1336 u82 82) u94 94),Z4834,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2241,Z5833,Z2241,Z2241⟩,⟨(R u127 Z3063 127),Z6556,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z691,Z4116,(R Z7288 u82 82),Z691⟩,⟨Z1453,(R Z5002 u100 100),Z1453,Z1453⟩,⟨Z2454,Z6019,Z2454,Z2454⟩,⟨(R Z3229 u94 94),Z6725,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨Z141,Z3495,Z6855,Z141⟩,⟨Z934,Z4468,Z7643,Z934⟩,⟨(R u40 Z1825 40),Z5521,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2701 49),(R (R Z6192 u82 82) u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u40 Z366 40),Z3737,Z7014,(R u40 Z366 40)⟩,⟨Z1235,Z4709,Z7839,Z1235⟩,⟨(R u40 (R u38 Z2043 38) 40),Z5706,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u113 Z2952 113),Z6420,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z565,Z3994,(R Z7175 u82 82),Z565⟩,⟨Z1375,(R Z4860 u100 100),Z1375,Z1375⟩,⟨Z2312,Z5869,Z2312,Z2312⟩,⟨(R u108 Z3109 108),Z6591,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z720 u94 94),Z4166,Z7322,(R Z720 u94 94)⟩,⟨Z1503,Z5052,Z1503,Z1503⟩,⟨(R u113 Z2528 113),Z6050,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),Z6746,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3292 127),Z6770,(R u65 Z25 65)⟩,⟨(R u79 Z748 79),Z4340,Z7360,(R u79 Z748 79)⟩,⟨Z1606,(R Z5138 u100 100),Z1606,Z1606⟩,⟨(R u49 Z2549 49),Z6092,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3560,Z6898,(R u1 Z206 1)⟩,⟨(R u20 Z986 20),Z4524,(R Z7694 u94 94),(R u20 Z986 20)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5574,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u86 Z2783 86),(R Z6230 u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z449 65),Z3820,(R Z7057 u94 94),(R u65 Z449 65)⟩,⟨Z1287,Z4747,Z1287,Z1287⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5751,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z2998,Z6486,Z2998,Z2998⟩⟩,⟨⟨(R u108 Z610 108),Z4040,(R Z7228 u82 82),(R u108 Z610 108)⟩,⟨(R u20 Z1405 20),Z4898,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2352,Z5958,Z2352,Z2352⟩,⟨(R u127 Z3165 127),Z6663,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3345,Z6815,(R u1 Z43 1)⟩,⟨(R u15 Z766 15),Z4380,Z7430,(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5179,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6125 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3616,Z6922,(R Z268 u22 22)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4580 u100 100),Z7738,(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u38 Z1944 38),(R Z5614 u100 100),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2841 127),Z6262,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u106 Z495 106),Z3864,(R Z7118 u94 94),(R u106 Z495 106)⟩,⟨Z1303,Z4811,Z1303,Z1303⟩,⟨(R u106 Z2181 106),(R Z5782 u100 100),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3025 63),(R Z6530 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4080,(R Z7255 u82 82),(R u79 Z658 79)⟩,⟨Z1432,(R Z4969 u100 100),Z1432,Z1432⟩,⟨Z2390,Z5992,Z2390,Z2390⟩,⟨Z3208,Z6704,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3451,(R Z6838 u94 94),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4432 u100 100),Z7591,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,(R Z5470 u100 100),Z1808,Z1808⟩,⟨(R u20 Z2665 20),Z6164,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u15 Z320 15),Z3690,(R Z6984 u94 94),(R u15 Z320 15)⟩,⟨Z1167,Z4682,Z7784,Z1167⟩,⟨(R u40 (R u38 Z2031 38) 40),Z5661,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u88 Z2903 88),Z6312,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z519 15),Z3886,Z7148,(R u15 Z519 15)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4839 u100 100),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u108 Z2274 108),Z5853,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3092 u44 44),Z6562,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z695,Z4132,(R Z7292 u82 82),Z695⟩,⟨Z1470,Z5011,Z1470,Z1470⟩,⟨(R Z2504 u104 104),Z6026,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3237 63),Z6730,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3510,Z6861,(R u20 Z158 20)⟩,⟨Z960,(R Z4476 u100 100),Z7649,Z960⟩,⟨Z1834,Z5531,Z1834,Z1834⟩,⟨(R u49 Z2719 49),(R Z6198 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z390,Z3758,Z7032,Z390⟩,⟨Z1247,Z4716,Z7850,Z1247⟩,⟨(R u40 Z2047 40),(R Z5712 u100 100),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u113 Z2958 113),Z6442,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z586,Z4002,(R Z7180 u82 82),Z586⟩,⟨Z1388,(R Z4865 u100 100),Z1388,Z1388⟩,⟨Z2321,Z5879,Z2321,Z2321⟩,⟨(R u108 Z3114 108),Z6599,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z726 15),Z4174,Z7330,(R u15 Z726 15)⟩,⟨Z1510,Z5102,Z1510,Z1510⟩,⟨(R u113 Z2532 113),(R Z6060 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3259 127),(R Z6751 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3265 63),(R Z6756 u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z734 15),Z4184,Z7340,(R u15 Z734 15)⟩,⟨(R Z1521 u22 22),Z5111,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2537 113),Z6067,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z172,Z3522,Z6878,Z172⟩,⟨(R Z966 u84 84),Z4498,Z7659,(R Z966 u84 84)⟩,⟨(R u38 Z1880 38),Z5541,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2738 113),(R Z6204 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z406,Z3763,(R Z7037 u82 82),Z406⟩,⟨Z1260,Z4726,Z1260,Z1260⟩,⟨Z2083,Z5728,Z2083,Z2083⟩,⟨Z2978,Z6455,Z2978,Z2978⟩⟩,⟨⟨(R Z591 u44 44),(R Z4012 u100 100),(R Z7190 u82 82),(R Z591 u44 44)⟩,⟨Z1394,Z4879,Z1394,Z1394⟩,⟨Z2338,Z5891,Z2338,Z2338⟩,⟨Z3124,Z6618,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3297 127),Z6778,(R u65 Z30 65)⟩,⟨(R u79 Z754 79),Z4354,Z7373,(R u79 Z754 79)⟩,⟨(R Z1631 u24 24),Z5147,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2570 113),Z6099,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3578,(R Z6907 u82 82),(R u65 Z226 65)⟩,⟨Z1023,Z4544,(R Z7710 u94 94),Z1023⟩,⟨(R u38 Z1933 38),Z5585,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2800 u102 102),Z6242,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z471,Z3842,(R Z7071 u94 94),Z471⟩,⟨Z1292,Z4757,Z1292,Z1292⟩,⟨(R u106 Z2168 106),(R Z5765 u100 100),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3005 106),(R Z6494 u94 94),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z622 15),Z4050,(R Z7237 u82 82),(R u15 Z622 15)⟩,⟨Z1410,Z4903,Z1410,Z1410⟩,⟨(R u38 Z2363 38),(R Z5964 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3188,Z6671,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3394,Z6821,(R u65 Z65 65)⟩,⟨(R u79 Z787 79),Z4400,Z7458,(R u79 Z787 79)⟩,⟨(R u106 Z1758 106),Z5189,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2633 113),Z6132,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3632,(R Z6935 u94 94),(R u86 Z285 86)⟩,⟨Z1129,Z4632,Z7746,Z1129⟩,⟨Z1989,Z5638,Z1989,Z1989⟩,⟨Z2859,Z6279,Z2859,Z2859⟩⟩,⟨⟨(R u106 Z500 106),Z3875,(R Z7125 u94 94),(R u106 Z500 106)⟩,⟨Z1308,Z4820,Z1308,Z1308⟩,⟨Z2204,(R Z5787 u100 100),Z2204,Z2204⟩,⟨(R u127 Z3049 127),Z6538,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z676,Z4100,(R Z7268 u82 82),Z676⟩,⟨(R Z1442 u84 84),Z4987,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6000,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3217,Z6713,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,Z6846,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4454,Z7632,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1814 u100 100),Z5506,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2694 u100 100),(R Z6172 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u79 Z340 79),Z3706,Z6993,(R u79 Z340 79)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4694,Z7805,(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u40 Z2036 40),(R Z5671 u100 100),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u49 Z2926 49),Z6338,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z544 79),Z3959,Z7167,(R u79 Z544 79)⟩,⟨Z1362,(R Z4849 u100 100),Z1362,Z1362⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5858,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R Z3097 u44 44),Z6568,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z706,Z4142,Z7299,Z706⟩,⟨Z1493,(R Z5020 u100 100),Z1493,Z1493⟩,⟨(R u49 Z2516 49),Z6032,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3247 63),Z6736,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3269 63),(R Z6762 u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z741 15),Z4318,(R Z7349 u94 94),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5123,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z6078,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3539,Z6882,(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z973 20),Z4506,Z7683,(R u20 Z973 20)⟩,⟨(R Z1919 u102 102),(R Z5547 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2745 113),(R Z6218 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3769,(R Z7043 u82 82),(R u1 Z424 1)⟩,⟨Z1268,Z4733,Z1268,Z1268⟩,⟨(R Z2105 u42 42),Z5739,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2989 u42 42),Z6464,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u108 Z601 108),Z4026,(R Z7199 u82 82),(R u108 Z601 108)⟩,⟨Z1398,Z4889,Z1398,Z1398⟩,⟨Z2343,Z5943,Z2343,Z2343⟩,⟨(R u127 Z3151 127),Z6623,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨Z35,Z3316,Z6783,Z35⟩,⟨(R u15 Z759 15),Z4362,Z7392,(R u15 Z759 15)⟩,⟨Z1659,(R Z5153 u100 100),Z1659,Z1659⟩,⟨(R Z2593 u82 82),Z6106,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u65 Z237 65),Z3593,(R Z6914 u82 82),(R u65 Z237 65)⟩,⟨(R Z1045 u22 22),Z4551,(R Z7728 u94 94),(R Z1045 u22 22)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5604,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u63 Z2821 63),Z6248,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z484 u42 42),Z3854,Z7106,(R Z484 u42 42)⟩,⟨Z1296,Z4763,Z1296,Z1296⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5775 u100 100),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3009,(R Z6503 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z634 15),Z4066,(R (R Z7245 u82 82) u94 94),(R u15 Z634 15)⟩,⟨(R u20 Z1414 20),(R Z4911 u100 100),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2377,Z5970,Z2377,Z2377⟩,⟨Z3196,Z6694,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3417,Z6828,(R Z87 u82 82)⟩,⟨(R u79 Z791 79),Z4410,Z7575,(R u79 Z791 79)⟩,⟨Z1773,Z5419,Z1773,Z1773⟩,⟨Z2645,Z6154,Z2645,Z2645⟩⟩,⟨⟨Z300,Z3639,Z6974,Z300⟩,⟨(R Z1153 u24 24),Z4640,Z7764,(R Z1153 u24 24)⟩,⟨Z2016,Z5648,Z2016,Z2016⟩,⟨(R Z2881 u24 24),Z6284,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u106 Z504 106),Z3879,Z7131,(R u106 Z504 106)⟩,⟨Z1324,Z4825,Z1324,Z1324⟩,⟨(R u108 Z2223 108),Z5825,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3057 127),Z6547,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z688,Z4110,(R Z7280 u82 82),Z688⟩,⟨(R Z1446 u84 84),Z4991,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6014,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3226 u94 94),(R Z6720 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3488,Z6852,(R u65 Z129 65)⟩,⟨(R u20 Z923 20),Z4462,(R Z7640 u94 94),(R u20 Z923 20)⟩,⟨Z1821,(R Z5511 u100 100),Z1821,Z1821⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6184 u82 82),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z346 79),Z3724,Z7000,(R u79 Z346 79)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4704,Z7815,(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u40 Z2040 40),Z5702,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2943 113),(R Z6406 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3980,Z7171,(R u79 Z556 79)⟩,⟨Z1369,Z4856,Z1369,Z1369⟩,⟨Z2300,Z5863,Z2300,Z2300⟩,⟨Z3106,Z6580,Z3106,Z3106⟩⟩,⟨⟨Z715,(R Z4152 u100 100),Z7306,Z715⟩,⟨(R Z1497 u94 94),Z5043,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2525 113),Z6038,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3251 127),Z6740,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3273 63),Z6767,(R u65 Z22 65)⟩,⟨(R u79 Z745 79),Z4326,Z7354,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5135,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),Z6088,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z194,Z3553,Z6889,Z194⟩,⟨(R u20 Z980 20),(R Z4514 u100 100),(R Z7688 u94 94),(R u20 Z980 20)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5562,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u38 Z2770 38),(R Z6226 u82 82),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u65 Z440 65),Z3792,(R Z7051 u82 82),(R u65 Z440 65)⟩,⟨Z1283,(R Z4741 u100 100),Z1283,Z1283⟩,⟨(R u106 Z2115 106),Z5748,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2994 106),Z6479,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u108 Z606 108),Z4034,(R Z7224 u82 82),(R u108 Z606 108)⟩,⟨(R u20 Z1402 20),Z4893,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2348,Z5955,Z2348,Z2348⟩,⟨(R u127 Z3162 127),Z6628,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3324,Z6791,(R u1 Z39 1)⟩,⟨(R u15 Z763 15),Z4370,Z7396,(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5168,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),Z6118,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u38 Z256 38),Z3613,Z6919,(R u38 Z256 38)⟩,⟨(R u86 Z1057 86),(R Z4574 u100 100),Z7733,(R u86 Z1057 86)⟩,⟨(R u38 Z1941 38),(R Z5609 u100 100),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2834 127),Z6255,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u106 Z489 106),Z3861,Z7115,(R u106 Z489 106)⟩,⟨Z1300,(R Z4803 u100 100),Z1300,Z1300⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5779 u100 100),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3018,(R Z6519 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z648 79),Z4074,(R Z7249 u82 82),(R u79 Z648 79)⟩,⟨Z1426,Z4965,Z1426,Z1426⟩,⟨Z2384,(R Z5986 u94 94),Z2384,Z2384⟩,⟨Z3200,Z6699,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3434,(R Z6835 u94 94),(R u1 Z92 1)⟩,⟨Z810,Z4422,(R Z7585 u94 94),Z810⟩,⟨Z1787,Z5463,Z1787,Z1787⟩,⟨(R u20 Z2657 20),Z6159,(R u20 Z2657 20),(R u20 Z2657 20)⟩⟩,⟨⟨(R u15 Z315 15),Z3647,Z6980,(R u15 Z315 15)⟩,⟨(R u88 Z1159 88),Z4676,Z7768,(R u88 Z1159 88)⟩,⟨(R Z2027 u104 104),Z5655,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2896,Z6292,Z2896,Z2896⟩⟩,⟨⟨(R u15 Z513 15),Z3883,Z7136,(R u15 Z513 15)⟩,⟨(R Z1337 u94 94),Z4836,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5834,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3068,Z6558,Z3068,Z3068⟩⟩,⟨⟨Z692,Z4118,(R Z7289 u82 82),Z692⟩,⟨Z1455,Z5008,Z1455,Z1455⟩,⟨(R Z2477 u44 44),Z6022,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3233 63),Z6727,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3496,Z6857,(R u20 Z149 20)⟩,⟨Z935,Z4470,Z7644,Z935⟩,⟨Z1828,(R Z5522 u100 100),Z1828,Z1828⟩,⟨(R u49 Z2706 49),(R Z6194 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3739,Z7023,(R Z374 u24 24)⟩,⟨Z1236,Z4710,Z7840,Z1236⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5707,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u113 Z2953 113),Z6426,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z567,Z3996,(R Z7176 u82 82),Z567⟩,⟨Z1376,(R Z4862 u100 100),Z1376,Z1376⟩,⟨Z2314,Z5870,Z2314,Z2314⟩,⟨(R u108 Z3111 108),Z6594,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z721 u94 94),Z4168,Z7324,(R Z721 u94 94)⟩,⟨Z1504,Z5054,Z1504,Z1504⟩,⟨(R u113 Z2529 113),Z6054,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3256 127),Z6747,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3293 127),Z6771,(R u65 Z26 65)⟩,⟨(R u79 Z749 79),Z4346,Z7361,(R u79 Z749 79)⟩,⟨(R Z1627 u24 24),Z5140,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2550 49),Z6094,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3561,Z6900,(R u1 Z207 1)⟩,⟨(R u20 Z990 20),Z4530,(R Z7695 u94 94),(R u20 Z990 20)⟩,⟨(R u38 Z1929 38),Z5577,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u86 Z2788 86),(R Z6231 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z452 65),Z3823,Z7058,(R u65 Z452 65)⟩,⟨Z1288,Z4748,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5752,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u106 Z3001 106),Z6487,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u108 Z611 108),Z4042,(R Z7229 u82 82),(R u108 Z611 108)⟩,⟨Z1406,Z4899,Z1406,Z1406⟩,⟨(R u38 Z2356 38),Z5959,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3166 127),Z6666,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3352,Z6817,(R u1 Z44 1)⟩,⟨(R u15 Z767 15),(R Z4382 u100 100),(R Z7441 u94 94),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5180,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6126 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z275,Z3617,Z6924,Z275⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4584 u100 100),Z7739,(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1977,(R Z5615 u100 100),Z1977,Z1977⟩,⟨(R u127 Z2846 127),Z6264,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z496,Z3866,(R Z7119 u94 94),Z496⟩,⟨Z1304,Z4812,Z1304,Z1304⟩,⟨(R u106 Z2182 106),(R Z5783 u100 100),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3035 63),(R Z6532 u94 94),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4082 u100 100),(R Z7256 u82 82),(R u79 Z659 79)⟩,⟨Z1433,Z4976,Z1433,Z1433⟩,⟨(R u106 Z2393 106),Z5994,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3209,Z6706,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z113,Z3452,Z6839,Z113⟩,⟨(R u49 (R u1 Z830 1) 49),Z4440,Z7594,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,(R Z5471 u100 100),Z1809,Z1809⟩,⟨(R u20 Z2666 20),Z6166,(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R u79 Z328 79),Z3697,(R Z6988 u94 94),(R u79 Z328 79)⟩,⟨Z1168,Z4684,Z7791,Z1168⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5662,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R Z2906 u104 104),Z6314,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z530 15),Z3902,Z7149,(R u15 Z530 15)⟩,⟨Z1341,Z4843,Z1341,Z1341⟩,⟨(R u108 Z2275 108),Z5854,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3093,Z6563,Z3093,Z3093⟩⟩,⟨⟨Z696,Z4134,Z7294,Z696⟩,⟨Z1471,(R Z5013 u100 100),Z1471,Z1471⟩,⟨(R u49 Z2509 49),Z6027,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3239 63),(R Z6731 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z159,Z3512,Z6862,Z159⟩,⟨Z961,Z4484,Z7650,Z961⟩,⟨(R u40 Z1837 40),(R Z5532 u100 100),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2727 113),(R Z6199 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3759,Z7033,(R u88 Z391 88)⟩,⟨Z1248,Z4718,Z7852,Z1248⟩,⟨(R u40 Z2048 40),(R Z5713 u100 100),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2961,Z6444,Z2961,Z2961⟩⟩,⟨⟨(R Z587 u44 44),Z4004,(R Z7184 u82 82),(R Z587 u44 44)⟩,⟨Z1389,(R Z4866 u100 100),Z1389,Z1389⟩,⟨Z2326,Z5883,Z2326,Z2326⟩,⟨Z3115,Z6600,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z727 15),Z4176,Z7331,(R u15 Z727 15)⟩,⟨Z1512,Z5103,Z1512,Z1512⟩,⟨(R u113 Z2533 113),Z6062,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3260 127),(R Z6752 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3266 63),(R Z6758 u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z735 15),Z4186,Z7341,(R u15 Z735 15)⟩,⟨(R Z1522 u22 22),Z5112,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2538 113),Z6068,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z178,Z3524,Z6879,Z178⟩,⟨(R Z967 u84 84),Z4500,Z7663,(R Z967 u84 84)⟩,⟨Z1911,(R Z5543 u100 100),Z1911,Z1911⟩,⟨(R u113 Z2739 113),(R Z6210 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3764,(R Z7040 u82 82),(R u1 Z411 1)⟩,⟨Z1262,Z4728,Z1262,Z1262⟩,⟨Z2095,Z5729,Z2095,Z2095⟩,⟨(R Z2986 u42 42),Z6456,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z594,Z4017,(R (R Z7191 u82 82) u94 94),Z594⟩,⟨Z1395,Z4880,Z1395,Z1395⟩,⟨Z2339,Z5915,Z2339,Z2339⟩,⟨(R u63 Z3127 63),Z6619,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3298 127),Z6780,(R u65 Z31 65)⟩,⟨(R u79 Z755 79),Z4356,Z7375,(R u79 Z755 79)⟩,⟨(R u88 Z1649 88),(R Z5149 u100 100),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2572 113),(R Z6102 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3579,(R Z6909 u82 82),(R u65 Z227 65)⟩,⟨Z1037,Z4546,(R Z7719 u94 94),Z1037⟩,⟨(R u38 Z1934 38),Z5587,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2806,Z6243,Z2806,Z2806⟩⟩,⟨⟨(R Z481 u42 42),Z3847,Z7095,(R Z481 u42 42)⟩,⟨Z1293,(R Z4758 u100 100),Z1293,Z1293⟩,⟨(R u106 Z2169 106),(R Z5766 u100 100),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3006,(R Z6495 u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z631 15),Z4052,(R (R Z7238 u82 82) u94 94),(R u15 Z631 15)⟩,⟨(R u20 Z1411 20),Z4908,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2364,Z5966,Z2364,Z2364⟩,⟨Z3190,Z6690,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3395,Z6825,(R u65 Z66 65)⟩,⟨(R u79 Z788 79),Z4404,(R Z7567 u94 94),(R u79 Z788 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5190,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2634 113),Z6136,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3633,(R Z6960 u94 94),(R u86 Z287 86)⟩,⟨Z1145,Z4634,Z7756,Z1145⟩,⟨Z1990,Z5639,Z1990,Z1990⟩,⟨Z2860,Z6280,Z2860,Z2860⟩⟩,⟨⟨(R u106 Z501 106),Z3876,(R Z7126 u94 94),(R u106 Z501 106)⟩,⟨Z1311,Z4822,Z1311,Z1311⟩,⟨(R Z2212 u44 44),(R Z5788 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),Z6539,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z677,Z4104,(R Z7269 u82 82),Z677⟩,⟨Z1443,Z4988,Z1443,Z1443⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6006,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3220,(R Z6714 u82 82),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,Z6847,(R u65 Z126 65)⟩,⟨(R Z889 u22 22),Z4456,(R Z7633 u94 94),(R Z889 u22 22)⟩,⟨(R Z1815 u100 100),Z5507,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2695 u84 84),(R Z6174 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u79 Z341 79),Z3716,Z6997,(R u79 Z341 79)⟩,⟨(R u88 Z1218 88),Z4696,Z7812,(R u88 Z1218 88)⟩,⟨(R u40 Z2037 40),Z5693,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u49 Z2930 49),Z6344,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3974,Z7168,(R u79 Z550 79)⟩,⟨Z1363,Z4851,Z1363,Z1363⟩,⟨(R u108 Z2287 108),Z5859,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3099,Z6570,Z3099,Z3099⟩⟩,⟨⟨Z708,Z4144,Z7303,Z708⟩,⟨(R Z1494 u94 94),Z5032,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2517 49),(R Z6034 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3248 127),(R Z6737 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3270 63),(R Z6763 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z742 79),Z4320,(R Z7350 u94 94),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5127,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z6079,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3540,Z6883,(R (R Z191 u84 84) u100 100)⟩,⟨(R u20 Z974 20),Z4508,Z7684,(R u20 Z974 20)⟩,⟨(R Z1920 u102 102),(R Z5548 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2753,(R Z6219 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z426 1),Z3771,(R Z7044 u82 82),(R u1 Z426 1)⟩,⟨Z1273,Z4737,Z1273,Z1273⟩,⟨(R Z2107 u42 42),Z5740,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2990 u42 42),Z6470,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z603,Z4028,(R Z7215 u82 82),Z603⟩,⟨(R u20 Z1399 20),Z4890,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2344,Z5947,Z2344,Z2344⟩,⟨(R u127 Z3152 127),Z6624,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,Z6784,(R u1 Z36 1)⟩,⟨(R u15 Z760 15),Z4364,Z7393,(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5154 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z6108,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z238 65),Z3595,(R Z6915 u82 82),(R u65 Z238 65)⟩,⟨(R Z1046 u22 22),(R Z4560 u100 100),(R Z7729 u94 94),(R Z1046 u22 22)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5605,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u63 Z2824 63),(R Z6250 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z485 u42 42),Z3858,(R Z7107 u94 94),(R Z485 u42 42)⟩,⟨Z1297,Z4764,Z1297,Z1297⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5776 u100 100),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u106 Z3010 106),(R Z6510 u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z645 79),Z4068,(R (R Z7246 u82 82) u94 94),(R u79 Z645 79)⟩,⟨Z1421,Z4917,Z1421,Z1421⟩,⟨Z2378,Z5978,Z2378,Z2378⟩,⟨Z3197,Z6695,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z88,Z3418,(R Z6829 u94 94),Z88⟩,⟨(R u79 Z792 79),Z4412,Z7577,(R u79 Z792 79)⟩,⟨Z1774,Z5420,Z1774,Z1774⟩,⟨Z2647,Z6155,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z308 15),Z3641,Z6976,(R u15 Z308 15)⟩,⟨(R Z1154 u24 24),Z4644,Z7765,(R Z1154 u24 24)⟩,⟨Z2019,Z5650,Z2019,Z2019⟩,⟨Z2886,Z6286,Z2886,Z2886⟩⟩,⟨⟨(R u106 Z505 106),Z3880,Z7133,(R u106 Z505 106)⟩,⟨Z1330,Z4827,Z1330,Z1330⟩,⟨(R u108 Z2224 108),Z5828,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3061 127),Z6548,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z689,Z4112,(R Z7281 u82 82),Z689⟩,⟨Z1447,Z4998,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6015,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3227 u94 94),Z6721,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3491,Z6853,(R u65 Z130 65)⟩,⟨(R u20 Z925 20),Z4464,(R Z7641 u94 94),(R u20 Z925 20)⟩,⟨Z1822,Z5519,Z1822,Z1822⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6186 u82 82),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨Z349,Z3733,Z7012,Z349⟩,⟨(R u88 Z1228 88),Z4706,Z7816,(R u88 Z1228 88)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5704,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u113 Z2946 113),Z6410,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3990,Z7172,(R u79 Z557 79)⟩,⟨Z1370,Z4857,Z1370,Z1370⟩,⟨Z2301,Z5864,Z2301,Z2301⟩,⟨(R u108 Z3107 108),Z6588,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z718 u94 94),Z4158,Z7320,(R Z718 u94 94)⟩,⟨Z1499,Z5047,Z1499,Z1499⟩,⟨(R u113 Z2526 113),Z6040,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3252 127),Z6744,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3274 63),(R Z6768 u94 94),(R u65 Z23 65)⟩,⟨(R u79 Z746 79),(R Z4330 u100 100),Z7358,(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5136,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),Z6090,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3557,(R Z6890 u94 94),(R u1 Z200 1)⟩,⟨(R u20 Z984 20),(R Z4516 u100 100),(R Z7689 u94 94),(R u20 Z984 20)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5563,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R Z2775 u22 22),(R Z6227 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z441 65),Z3810,(R Z7052 u82 82),(R u65 Z441 65)⟩,⟨Z1285,Z4743,Z1285,Z1285⟩,⟨(R u106 Z2116 106),Z5749,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2995,Z6482,Z2995,Z2995⟩⟩,⟨⟨(R u108 Z607 108),Z4036,(R Z7226 u82 82),(R u108 Z607 108)⟩,⟨(R u20 Z1403 20),Z4894,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u38 Z2350 38),Z5956,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3163 127),Z6658,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3325,(R Z6807 u94 94),(R u1 Z40 1)⟩,⟨(R u15 Z764 15),Z4374,(R Z7412 u94 94),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5169,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),Z6122,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3614,Z6920,(R u38 Z262 38)⟩,⟨(R u86 Z1058 86),(R Z4576 u100 100),Z7735,(R u86 Z1058 86)⟩,⟨(R u38 Z1942 38),(R Z5611 u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2837 127),Z6256,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z491,Z3862,Z7116,Z491⟩,⟨Z1301,Z4809,Z1301,Z1301⟩,⟨(R u106 Z2179 106),(R Z5780 u100 100),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3023 63),(R Z6522 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4076,(R Z7253 u82 82),(R u79 Z656 79)⟩,⟨Z1427,Z4966,Z1427,Z1427⟩,⟨(R u106 Z2386 106),Z5990,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3201,Z6702,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3436,(R Z6836 u94 94),(R u1 Z100 1)⟩,⟨Z811,Z4424,(R Z7586 u94 94),Z811⟩,⟨Z1788,(R Z5465 u100 100),Z1788,Z1788⟩,⟨Z2661,Z6162,Z2661,Z2661⟩⟩,⟨⟨(R u15 Z317 15),Z3649,Z6981,(R u15 Z317 15)⟩,⟨(R u88 Z1161 88),Z4678,Z7772,(R u88 Z1161 88)⟩,⟨(R Z2028 u104 104),Z5659,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u88 Z2898 88),(R Z6308 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z517 15),Z3884,Z7137,(R u15 Z517 15)⟩,⟨(R Z1338 u82 82),Z4837,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5835,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3071,Z6559,Z3071,Z3071⟩⟩,⟨⟨Z693,Z4120,(R Z7290 u82 82),Z693⟩,⟨Z1464,Z5009,Z1464,Z1464⟩,⟨(R u108 Z2492 108),Z6023,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3234 63),Z6728,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z150,Z3498,Z6859,Z150⟩,⟨Z936,Z4472,Z7646,Z936⟩,⟨(R u40 Z1830 40),Z5528,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2707 49),(R Z6195 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3741,Z7024,(R u88 Z382 88)⟩,⟨Z1238,Z4712,Z7841,Z1238⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z5709 u100 100),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u113 Z2955 113),Z6434,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z576,Z3998,(R (R Z7177 u82 82) u94 94),Z576⟩,⟨Z1381,(R Z4863 u100 100),Z1381,Z1381⟩,⟨Z2318,Z5872,Z2318,Z2318⟩,⟨Z3112,Z6595,Z3112,Z3112⟩⟩,⟨⟨(R Z722 u94 94),Z4170,Z7328,(R Z722 u94 94)⟩,⟨Z1506,Z5055,Z1506,Z1506⟩,⟨(R u113 Z2530 113),Z6056,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),(R Z6748 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3294 127),Z6775,(R u65 Z27 65)⟩,⟨(R u79 Z750 79),Z4348,Z7366,(R u79 Z750 79)⟩,⟨(R Z1628 u24 24),Z5144,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2551 49),Z6095,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3566,(R Z6901 u82 82),(R u1 Z213 1)⟩,⟨(R (R u20 Z991 20) u24 24),Z4534,(R Z7696 u94 94),(R (R u20 Z991 20) u24 24)⟩,⟨(R u38 Z1930 38),Z5581,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u86 Z2792 86),(R Z6232 u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z455,Z3829,Z7064,Z455⟩,⟨Z1289,Z4749,Z1289,Z1289⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5762 u100 100),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3002,Z6488,Z3002,Z3002⟩⟩,⟨⟨Z612,Z4044,(R Z7234 u82 82),Z612⟩,⟨Z1407,Z4900,Z1407,Z1407⟩,⟨(R u38 Z2357 38),Z5960,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3175,Z6667,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3372,(R Z6818 u94 94),(R u1 Z45 1)⟩,⟨(R u15 Z768 15),(R Z4384 u100 100),(R Z7443 u94 94),(R u15 Z768 15)⟩,⟨Z1712,Z5183,Z1712,Z1712⟩,⟨(R u113 Z2623 113),(R Z6128 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3618,Z6928,(R u86 Z276 86)⟩,⟨(R u86 Z1112 86),(R Z4586 u100 100),Z7740,(R u86 Z1112 86)⟩,⟨(R u40 Z1978 40),(R Z5616 u100 100),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2849 127),Z6270,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z497,Z3868,(R Z7120 u94 94),Z497⟩,⟨Z1305,Z4815,Z1305,Z1305⟩,⟨(R u106 Z2187 106),(R Z5784 u100 100),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3036 63),Z6534,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4084 u100 100),(R Z7259 u82 82),(R u79 Z660 79)⟩,⟨Z1436,Z4977,Z1436,Z1436⟩,⟨(R Z2398 u102 102),Z5995,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3211,Z6707,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3454,Z6840,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4448,Z7596,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1810,(R Z5472 u100 100),Z1810,Z1810⟩,⟨(R u20 Z2667 20),Z6167,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u79 Z331 79),Z3699,(R Z6989 u94 94),(R u79 Z331 79)⟩,⟨Z1181,Z4688,Z7793,Z1181⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z5666 u100 100),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z2912,Z6316,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z531 15),Z3915,Z7150,(R u15 Z531 15)⟩,⟨Z1343,Z4845,Z1343,Z1343⟩,⟨(R u108 Z2278 108),Z5855,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3094 u44 44),Z6564,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z697,Z4136,Z7295,Z697⟩,⟨Z1490,(R Z5017 u100 100),Z1490,Z1490⟩,⟨(R u49 Z2510 49),Z6028,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3241 63),Z6732,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3515,Z6870,(R u20 Z160 20)⟩,⟨Z962,Z4490,Z7651,Z962⟩,⟨Z1871,Z5538,Z1871,Z1871⟩,⟨(R u113 Z2731 113),(R Z6200 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3760,Z7034,(R u88 Z393 88)⟩,⟨Z1256,Z4720,Z1256,Z1256⟩,⟨(R u40 Z2049 40),(R Z5714 u100 100),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2965,Z6446,Z2965,Z2965⟩⟩,⟨⟨(R Z588 u44 44),Z4006,(R Z7185 u82 82),(R Z588 u44 44)⟩,⟨Z1390,(R Z4867 u100 100),Z1390,Z1390⟩,⟨Z2327,(R Z5886 u82 82),Z2327,Z2327⟩,⟨(R u108 Z3116 108),Z6608,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z730 15),Z4178,(R Z7332 u94 94),(R u15 Z730 15)⟩,⟨Z1513,Z5104,Z1513,Z1513⟩,⟨(R u113 Z2534 113),Z6063,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3261 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3267 63),(R Z6760 u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z736 15),Z4188,(R Z7343 u94 94),(R u15 Z736 15)⟩,⟨Z1553,Z5114,Z1553,Z1553⟩,⟨(R u113 Z2540 113),Z6070,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3525,Z6880,(R Z188 u84 84)⟩,⟨Z969,Z4502,Z7665,Z969⟩,⟨Z1912,(R Z5545 u100 100),Z1912,Z1912⟩,⟨(R u113 Z2743 113),(R Z6211 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3765,(R Z7041 u82 82),(R u1 Z414 1)⟩,⟨Z1264,Z4730,Z1264,Z1264⟩,⟨Z2096,Z5731,Z2096,Z2096⟩,⟨Z2987,Z6458,Z2987,Z2987⟩⟩,⟨⟨(R u108 Z595 108),Z4018,(R Z7194 u82 82),(R u108 Z595 108)⟩,⟨(R u20 Z1396 20),Z4881,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2341,Z5918,Z2341,Z2341⟩,⟨(R u63 Z3128 63),Z6620,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3299 127),Z6781,(R u65 Z32 65)⟩,⟨(R u79 Z757 79),Z4358,Z7376,(R u79 Z757 79)⟩,⟨(R u88 Z1650 88),(R Z5151 u100 100),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2573 113),(R Z6103 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3589,(R Z6911 u82 82),(R u65 Z232 65)⟩,⟨Z1038,Z4548,(R Z7720 u94 94),Z1038⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5594,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u63 Z2814 63),Z6244,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z482 u42 42),Z3848,(R Z7096 u94 94),(R Z482 u42 42)⟩,⟨Z1294,Z4760,Z1294,Z1294⟩,⟨(R u106 Z2170 106),(R Z5767 u100 100),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3007 106),(R Z6498 u94 94),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z632 15),Z4062,(R (R Z7240 u82 82) u94 94),(R u15 Z632 15)⟩,⟨(R u20 Z1412 20),Z4909,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u38 Z2368 38),Z5967,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3194,Z6691,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3397,Z6826,(R u65 Z68 65)⟩,⟨(R u79 Z789 79),Z4406,Z7569,(R u79 Z789 79)⟩,⟨Z1765,Z5191,Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6138,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3635,Z6970,(R u86 Z290 86)⟩,⟨Z1148,Z4636,Z7758,Z1148⟩,⟨Z1996,Z5643,Z1996,Z1996⟩,⟨(R u40 Z2871 40),Z6282,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z502,Z3877,(R Z7127 u94 94),Z502⟩,⟨Z1317,Z4823,Z1317,Z1317⟩,⟨(R Z2214 u44 44),Z5823,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),Z6540,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z679,Z4106,(R Z7270 u82 82),Z679⟩,⟨(R Z1444 u84 84),Z4989,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6007,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3224,Z6715,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,Z6848,(R u65 Z127 65)⟩,⟨Z917,Z4458,(R Z7634 u94 94),Z917⟩,⟨Z1817,Z5509,Z1817,Z1817⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6176 u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z343 79),Z3719,Z6998,(R u79 Z343 79)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4698,Z7813,(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u40 Z2038 40),Z5694,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u49 Z2932 49),Z6346,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3976,Z7169,(R u79 Z551 79)⟩,⟨Z1364,Z4853,Z1364,Z1364⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5860,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u108 Z3100 108),Z6572,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z710,Z4146,Z7304,Z710⟩,⟨(R Z1495 u94 94),Z5033,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2518 49),(R Z6035 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),Z6738,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3271 63),Z6764,(R u65 Z20 65)⟩,⟨(R u79 Z743 79),Z4322,(R Z7351 u94 94),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5128 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z6086,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3542,(R Z6884 u82 82),(R (R Z192 u84 84) u100 100)⟩,⟨(R u20 Z978 20),Z4510,Z7685,(R u20 Z978 20)⟩,⟨(R Z1922 u102 102),(R Z5549 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u38 Z2761 38),(R Z6222 u82 82),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3773,(R Z7049 u82 82),(R u65 Z434 65)⟩,⟨Z1274,Z4738,Z1274,Z1274⟩,⟨(R Z2108 u42 42),Z5743,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2991 u42 42),Z6472,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u108 Z604 108),Z4030,(R (R Z7216 u82 82) u94 94),(R u108 Z604 108)⟩,⟨Z1400,Z4891,Z1400,Z1400⟩,⟨Z2345,Z5951,Z2345,Z2345⟩,⟨(R u127 Z3153 127),Z6626,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,Z6789,(R u1 Z37 1)⟩,⟨(R u15 Z761 15),Z4366,Z7394,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5155 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2595 49),Z6110,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3596,(R Z6916 u82 82),(R u65 Z239 65)⟩,⟨(R Z1048 u22 22),(R Z4568 u100 100),(R Z7730 u94 94),(R Z1048 u22 22)⟩,⟨(R u40 (R u38 Z1939 38) 40),Z5606,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u63 Z2826 63),(R Z6252 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z486,Z3859,Z7108,Z486⟩,⟨Z1298,Z4766,Z1298,Z1298⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5777 u100 100),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u106 Z3011 106),(R Z6511 u94 94),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z646 79),Z4070,(R (R Z7247 u82 82) u94 94),(R u79 Z646 79)⟩,⟨Z1423,Z4918,Z1423,Z1423⟩,⟨(R u106 Z2380 106),Z5982,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3198,Z6696,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3420,(R Z6830 u94 94),(R u1 Z89 1)⟩,⟨(R u79 Z793 79),Z4418,(R Z7578 u94 94),(R u79 Z793 79)⟩,⟨Z1785,Z5442,Z1785,Z1785⟩,⟨Z2655,Z6156,Z2655,Z2655⟩⟩,⟨⟨(R u15 Z309 15),Z3642,Z6978,(R u15 Z309 15)⟩,⟨(R u88 Z1156 88),Z4648,Z7766,(R u88 Z1156 88)⟩,⟨(R Z2024 u104 104),Z5651,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u88 Z2889 88),Z6288,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z506,Z3881,Z7134,Z506⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4828 u100 100),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2230,Z5832,Z2230,Z2230⟩,⟨(R u127 Z3062 127),Z6555,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z690,Z4114,(R Z7287 u82 82),Z690⟩,⟨Z1452,Z5001,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6018,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3228 u94 94),Z6723,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨Z139,Z3493,Z6854,Z139⟩,⟨(R u20 Z926 20),Z4466,(R Z7642 u94 94),(R u20 Z926 20)⟩,⟨(R u40 Z1824 40),Z5520,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2700,(R (R Z6190 u82 82) u94 94),Z2700,Z2700⟩⟩,⟨⟨Z353,Z3735,Z7013,Z353⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4708,Z7837,(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u40 (R u38 Z2042 38) 40),Z5705,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u113 Z2947 113),Z6416,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z562,Z3992,(R Z7173 u82 82),Z562⟩,⟨Z1371,Z4858,Z1371,Z1371⟩,⟨Z2302,Z5865,Z2302,Z2302⟩,⟨Z3108,Z6590,Z3108,Z3108⟩⟩,⟨⟨Z719,Z4160,(R Z7321 u94 94),Z719⟩,⟨Z1501,Z5051,Z1501,Z1501⟩,⟨(R u113 Z2527 113),Z6042,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),Z6745,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3291 127),Z6769,(R u65 Z24 65)⟩,⟨(R u79 Z747 79),(R Z4332 u100 100),Z7359,(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5137,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),Z6091,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3559,Z6893,(R u1 Z201 1)⟩,⟨(R u20 Z985 20),Z4522,(R Z7693 u94 94),(R u20 Z985 20)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5573,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨Z2781,(R Z6228 u82 82),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z446 65),Z3813,Z7055,(R u65 Z446 65)⟩,⟨Z1286,Z4745,Z1286,Z1286⟩,⟨Z2135,Z5750,Z2135,Z2135⟩,⟨(R u106 Z2997 106),Z6483,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u108 Z609 108),Z4038,(R (R Z7227 u82 82) u94 94),(R u108 Z609 108)⟩,⟨Z1404,Z4897,Z1404,Z1404⟩,⟨Z2351,Z5957,Z2351,Z2351⟩,⟨(R u127 Z3164 127),Z6659,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3327,Z6808,(R u1 Z41 1)⟩,⟨(R u15 Z765 15),Z4378,(R Z7423 u94 94),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5178,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2619,Z6124,Z2619,Z2619⟩⟩,⟨⟨(R u38 Z265 38),Z3615,(R Z6921 u94 94),(R u38 Z265 38)⟩,⟨Z1075,(R Z4578 u100 100),Z7737,Z1075⟩,⟨(R u38 Z1943 38),(R Z5613 u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2840 127),Z6260,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u106 Z492 106),Z3863,Z7117,(R u106 Z492 106)⟩,⟨Z1302,Z4810,Z1302,Z1302⟩,⟨(R u106 Z2180 106),(R Z5781 u100 100),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3024 63),(R Z6523 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4078,(R Z7254 u82 82),(R u79 Z657 79)⟩,⟨Z1430,Z4968,Z1430,Z1430⟩,⟨(R u106 Z2387 106),Z5991,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3203,Z6703,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3437,(R Z6837 u94 94),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4426,(R Z7587 u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1789,(R Z5469 u100 100),Z1789,Z1789⟩,⟨Z2664,Z6163,Z2664,Z2664⟩⟩,⟨⟨(R u15 Z318 15),Z3651,(R Z6982 u94 94),(R u15 Z318 15)⟩,⟨(R u88 Z1162 88),Z4680,Z7773,(R u88 Z1162 88)⟩,⟨Z2029,Z5660,Z2029,Z2029⟩,⟨(R u88 Z2900 88),Z6310,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z518 15),Z3885,Z7139,(R u15 Z518 15)⟩,⟨(R (R Z1339 u82 82) u94 94),Z4838,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5836,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3086,Z6560,Z3086,Z3086⟩⟩,⟨⟨Z694,Z4130,(R Z7291 u82 82),Z694⟩,⟨Z1465,Z5010,Z1465,Z1465⟩,⟨(R u108 Z2493 108),Z6024,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3235 63),Z6729,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3508,Z6860,(R u20 Z155 20)⟩,⟨Z943,(R Z4474 u100 100),Z7648,Z943⟩,⟨(R u40 Z1831 40),Z5529,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2712 49),(R Z6196 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3756,Z7031,(R u88 Z385 88)⟩,⟨Z1239,Z4714,Z7849,Z1239⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z5711 u100 100),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u113 Z2956 113),Z6438,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z579,Z4000,(R Z7178 u82 82),Z579⟩,⟨Z1382,(R Z4864 u100 100),Z1382,Z1382⟩,⟨Z2319,Z5875,Z2319,Z2319⟩,⟨(R u108 Z3113 108),Z6596,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z723 u94 94),Z4172,Z7329,(R Z723 u94 94)⟩,⟨Z1507,(R Z5092 u100 100),Z1507,Z1507⟩,⟨(R u113 Z2531 113),(R Z6058 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3258 127),(R Z6749 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3295 127),Z6776,(R u65 Z28 65)⟩,⟨(R u79 Z751 79),Z4350,Z7367,(R u79 Z751 79)⟩,⟨Z1629,Z5145,Z1629,Z1629⟩,⟨(R u113 Z2568 113),Z6096,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3572,(R Z6905 u82 82),(R u65 Z221 65)⟩,⟨(R (R u20 Z992 20) u24 24),Z4538,(R Z7702 u94 94),(R (R u20 Z992 20) u24 24)⟩,⟨(R u38 Z1931 38),Z5583,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u86 Z2794 86),Z6234,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z459,Z3830,Z7065,Z459⟩,⟨Z1290,Z4754,Z1290,Z1290⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5763 u100 100),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 Z3003 106),Z6490,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z618,Z4046,(R Z7235 u82 82),Z618⟩,⟨(R u20 Z1408 20),Z4901,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2358,(R Z5962 u82 82),Z2358,Z2358⟩,⟨Z3177,Z6668,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,Z6819,(R u65 Z62 65)⟩,⟨(R u79 Z785 79),Z4392,Z7444,(R u79 Z785 79)⟩,⟨(R u38 Z1724 38),Z5186,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u113 Z2624 113),Z6130,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3619,Z6929,(R u86 Z281 86)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4588 u100 100),Z7744,(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u40 Z1983 40),Z5628,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2852 127),Z6272,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u106 Z498 106),Z3873,(R Z7122 u94 94),(R u106 Z498 106)⟩,⟨Z1306,(R Z4816 u100 100),Z1306,Z1306⟩,⟨Z2189,(R Z5785 u100 100),Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z6535,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z669,Z4092,(R Z7261 u82 82),Z669⟩,⟨Z1439,Z4980,Z1439,Z1439⟩,⟨Z2401,Z5996,Z2401,Z2401⟩,⟨Z3214,Z6711,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3456,Z6844,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4450,Z7604,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1812 u100 100),Z5495,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2678,Z6168,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z334 79),Z3703,(R Z6990 u94 94),(R u79 Z334 79)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4690,Z7794,(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z5668 u100 100),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u49 Z2920 49),Z6334,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z539 79),Z3922,Z7151,(R u79 Z539 79)⟩,⟨Z1344,Z4847,Z1344,Z1344⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5856,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R Z3095 u44 44),Z6566,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z702,Z4138,(R Z7296 u94 94),Z702⟩,⟨Z1491,(R Z5018 u100 100),Z1491,Z1491⟩,⟨(R u49 Z2511 49),Z6030,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3242 63),Z6733,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3517,Z6871,(R u20 Z161 20)⟩,⟨(R Z964 u84 84),Z4492,Z7657,(R Z964 u84 84)⟩,⟨(R u38 Z1873 38),Z5539,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2732 113),(R Z6202 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3761,Z7035,(R u88 Z396 88)⟩,⟨Z1257,Z4722,Z1257,Z1257⟩,⟨(R u40 Z2050 40),(R Z5715 u100 100),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2966,(R Z6450 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R Z589 u44 44),Z4008,(R Z7186 u82 82),(R Z589 u44 44)⟩,⟨Z1392,Z4877,Z1392,Z1392⟩,⟨Z2329,(R Z5887 u82 82),Z2329,Z2329⟩,⟨(R u108 Z3117 108),Z6615,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z731 15),Z4180,Z7333,(R u15 Z731 15)⟩,⟨Z1516,(R Z5105 u100 100),Z1516,Z1516⟩,⟨(R u113 Z2535 113),Z6064,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3263 127),(R Z6754 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38081 ok38081)
