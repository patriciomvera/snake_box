import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s24316 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309873) (lf 57349) (lf 57349)) (node (lf 15100813469) (lf 8265123208911926280208) (lf 15100813469) (lf 15100813469)) (node (lf 13893165191) (lf 1004418175020449804) (lf 13893165191) (lf 13893165191)) (node (lf 15906726091) (lf 7305793440084505690132) (lf 15906726091) (lf 15906726091))) (node (node (lf 11342585993) (lf 3342691) (lf 11342585993) (lf 11342585993)) (node (lf 15772016811) (lf 8043618178033072422952) (lf 15772016811) (lf 15772016811)) (node (lf 8929206032956583854226) (lf 1062954526560845862) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315699) (lf 6936777503711955402790) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 837761900606865448) (lf 5570207763) (lf 5570207763)) (node (lf 16443187349) (lf 105565330604086) (lf 16443187349) (lf 16443187349)) (node (lf 121510733439131) (lf 1004418178912763974) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 9002902918560800620594) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 1135024766928781398) (lf 12550643867) (lf 12550643867)) (node (lf 1423205656265465884) (lf 117661971955796) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 106994141370981130044981282) (lf 828737103596027912) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249050865))) (node (node (node (lf 1597575) (lf 3277117) (lf 1597575) (lf 1597575)) (node (lf 10773348921001831055364) (lf 7084333436405832597532) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175328519691862294538) (lf 945860935041040404) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091627) (lf 909820588183601188) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624369291) (lf 3228021) (lf 13624369291) (lf 13624369291)) (node (lf 26941189349415) (lf 119858042454056) (lf 26941189349415) (lf 26941189349415)) (node (lf 7852433477) (lf 6375997488) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028069) (lf 1098971775351783466) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1243039678052057092) (lf 1008913531129298998) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 101717107859607) (lf 7822284280641524072506) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 1098993770618060882) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719069) (lf 7748542341442337062972) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280084) (lf 6862945479326081286160) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 138553498501216) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 1098955282677366796) (lf 1876069) (lf 1876069)) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3211591) (lf 4630814725) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 113260167282716) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405532717255) (lf 107758515421220) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 1098976173398310948) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 62126769446959) (lf 9298167911833444024360) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704470204565) (lf 1062972119552196658) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 882808885621522480) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295474325) (lf 1008911880586788928) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 8855446063959214129210) (lf 12953526455) (lf 12953526455)) (node (lf 1008927827197329564) (lf 9002641686692668473352) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 1007735)) (node (node (lf 8117414155484147122316) (lf 7084369458605781860368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 8855446078252865290324) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 846758097832935444) (lf 6912794663) (lf 6912794663)) (lf 3293461))) (node (node (node (lf 13355835527) (lf 3277139) (lf 13355835527) (lf 13355835527)) (node (lf 10920724719606218145828) (lf 9298275991627431346204) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 50033618231379) (lf 134148203995172) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194349) (lf 1098993765584617508) (lf 16175194349) (lf 16175194349))) (node (node (lf 26939175837705) (lf 756694358065217564) (lf 26939175837705) (lf 26939175837705)) (node (lf 12282388627) (lf 116559910174766) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951382) (lf 1004413780731969604) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114361) (lf 129749620490288) (lf 16712114361) (lf 16712114361))) (node (node (lf 12416458901) (lf 16913031292) (lf 12416458901) (lf 12416458901)) (node (lf 94905178124558541550665754) (lf 9150539929242110165056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838161) (lf 7231871349203642138632) (lf 8657838161) (lf 8657838161)) (lf 2023615)) (node (node (lf 1826971) (lf 119856431841296) (lf 1826971) (lf 1826971)) (node (lf 1459221259480481796) (lf 860288693024784392) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175112361) (lf 990873288056373268) (lf 16175112361) (lf 16175112361)) (lf 3162407)))) (node (node (node (node (lf 90119) (lf 3277107) (lf 90119) (lf 90119)) (node (lf 12953329809) (lf 9298239956233342550032) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 105013292859412) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 9002902902068126203924) (lf 16846250187) (lf 16846250187))) (node (node (lf 1138699) (lf 3260781) (lf 1138699) (lf 1138699)) (node (lf 8633913991695749628042) (lf 105564391079976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5704933445) (lf 882810541734133802) (lf 5704933445) (lf 5704933445)) (node (lf 68727597867109) (lf 9002893904764476096550) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10134659219) (lf 1008898686447255592) (lf 10134659219) (lf 10134659219)) (node (lf 134152768077972) (lf 113261912113206) (lf 134152768077972) (lf 134152768077972)) (node (lf 120410684874907) (lf 1004418179181199434) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 9003001997752602951730) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627467) (lf 1117015865977405536) (lf 12550627467) (lf 12550627467)) (node (lf 12685107357) (lf 136353669906516) (lf 12685107357) (lf 12685107357)) (node (lf 1876163) (lf 666609713080860684) (lf 1876163) (lf 1876163)) (lf 17249018081))) (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 100066027552796) (lf 56628003282983) (lf 56628003282983)) (node (lf 1053962173398212802) (lf 1098983322371915796) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175177957) (lf 107756703318052) (lf 16175177957) (lf 16175177957))) (node (node (lf 15944059559947) (lf 3252619) (lf 15944059559947) (lf 15944059559947)) (node (lf 91277957943850287122137102) (lf 138549740404776) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132995510293) (lf 122610311200816) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114389) (lf 882803388063301680) (lf 16712114389) (lf 16712114389))) (node (node (lf 1220755) (lf 13087752250) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651925142) (lf 113262180548666) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556701) (lf 1099008064269221996) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664527037) (lf 9002956967253887303740) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86322065875085) (lf 7895963147455695224848) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581247) (lf 7896161339924160348238) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 828739302619283468) (lf 7852564549) (lf 7852564549)) (lf 3178765))) (node (node (node (lf 10000375941) (lf 3342663) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 123155772080156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 111063492804644) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911055) (lf 1062950674377408548) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 102265520676922) (lf 9731956875) (lf 9731956875)) (node (lf 62125695639569) (lf 102266258800686) (lf 62125695639569) (lf 62125695639569)) (node (lf 1098995421161226388) (lf 1004410481391730744) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577650871) (lf 945863679390810160) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237127) (lf 14228414548) (lf 1237127) (lf 1237127)) (node (lf 1581241) (lf 116561118134336) (lf 1581241) (lf 1581241)) (node (lf 1135030266232471708) (lf 6936642379230459625480) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 115457138689183988937637950)) (node (node (lf 778273) (lf 102264245534736) (lf 778273) (lf 778273)) (node (lf 1597507) (lf 9298167937122211463254) (lf 1597507) (lf 1597507)) (node (lf 1892519) (lf 945837291111481364) (lf 1892519) (lf 1892519)) (lf 3490077))) (node (node (node (lf 1122313) (lf 3277145) (lf 1122313) (lf 1122313)) (node (lf 12416524455) (lf 95668786282536) (lf 12416524455) (lf 12416524455)) (node (lf 102158438002440724053245970) (lf 860285396503117862) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 7453250308979743342630) (lf 7852679251) (lf 7852679251))) (node (node (lf 82208726765350394861289480) (lf 10940022812) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16308920467) (lf 131953073193006) (lf 16308920467) (lf 16308920467)) (node (lf 8120885333) (lf 945863686705791044) (lf 8120885333) (lf 8120885333)) (node (lf 8389615707) (lf 1098993765584617520) (lf 8389615707) (lf 8389615707))) (node (node (lf 87970997764232) (lf 1080977171206242382) (lf 87970997764232) (lf 87970997764232)) (node (lf 9224227824150620029098) (lf 9150593972437638709312) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709958095008) (lf 828737101985349640) (lf 123709958095008) (lf 123709958095008)) (lf 2105473)) (node (node (lf 1564815) (lf 138548129792016) (lf 1564815) (lf 1564815)) (node (lf 14295801989) (lf 1098953083654496264) (lf 14295801989) (lf 14295801989)) (node (lf 16712081577) (lf 7231925398996240449556) (lf 16712081577) (lf 16712081577)) (lf 3424553)))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 92369446043676) (lf 319523) (lf 319523)) (node (lf 1613961) (lf 105013292957716) (lf 1613961) (lf 1613961)) (node (lf 1941613) (lf 9003001981259928535060) (lf 1941613) (lf 1941613))) (node (node (lf 5033517067) (lf 3408241) (lf 5033517067) (lf 5033517067)) (node (lf 15906349197) (lf 8043645199630836695080) (lf 15906349197) (lf 15906349197)) (node (lf 64327672045651) (lf 1004423674591936554) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724918087124272316500) (lf 9002920926362240368678) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161207443) (lf 1008913530592428078) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 136351656640566) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 1099000918181838922) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 8707746009480191049784) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069845) (lf 6198808649475800924176) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980123837) (lf 131955757547606) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 891789696731217932) (lf 1892547) (lf 1892547)) (lf 17248821441))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 7822257242551085383708) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478159274122) (lf 105014769303588) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 115454224236580) (lf 1957999) (lf 1957999))) (node (node (lf 1206980094170578948) (lf 3187075) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1071961176664260774) (lf 8855392010868080934952) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206611) (lf 860288695843356722) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023543) (lf 1098976173398310960) (lf 2023543) (lf 2023543))) (node (node (lf 14295408787) (lf 1008908582051905594) (lf 14295408787) (lf 14295408787)) (node (lf 35737953558569) (lf 131953878499386) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766869) (lf 6124949611188743929864) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345131196) (lf 9002902928456405270596) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121506840682637) (lf 6862972500923845558288) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581121) (lf 9150548944137946316878) (lf 1581121) (lf 1581121)) (node (lf 2007269) (lf 7305793435686459179020) (lf 2007269) (lf 2007269)) (lf 3326221))) (node (node (node (lf 1543577607) (lf 3293515) (lf 1543577607) (lf 1543577607)) (node (lf 22542605918217) (lf 7896134290838605381660) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 14965932068) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 945863679390810148) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 864780748316999696) (lf 11745222795) (lf 11745222795)) (node (lf 11216124826914795094032) (lf 105564793733166) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5839151127) (lf 891816085010505788) (lf 5839151127) (lf 5839151127)) (node (lf 8658034805) (lf 108857020432432) (lf 8658034805) (lf 8658034805))) (node (node (lf 14429642899) (lf 14631067738) (lf 14429642899) (lf 14429642899)) (node (lf 2039993) (lf 131954281152576) (lf 2039993) (lf 2039993)) (node (lf 778327) (lf 747672307484622856) (lf 778327) (lf 778327)) (lf 2105567)) (node (node (lf 1319067) (lf 7822284257551779889168) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 9298240000213807661152) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 6936723450620822208532) (lf 15503777959) (lf 15503777959)) (lf 3473695))) (node (node (node (lf 1188972292462395396) (lf 3318163) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1400875) (lf 6863008542915004121128) (lf 1400875) (lf 1400875)) (node (lf 118211795902611) (lf 1004410480183771174) (lf 118211795902611) (lf 118211795902611)) (node (lf 7718199347) (lf 882796790993518630) (lf 7718199347) (lf 7718199347))) (node (node (lf 79724123619464) (lf 963877533110681628) (lf 79724123619464) (lf 79724123619464)) (node (lf 12685090995) (lf 9298113871936450363438) (lf 12685090995) (lf 12685090995)) (node (lf 189124053827668) (lf 990899676537126980) (lf 189124053827668) (lf 189124053827668)) (node (lf 16980599019) (lf 7231952437086679138354) (lf 16980599019) (lf 16980599019))) (node (node (lf 101165808386184) (lf 1008922877850550356) (lf 101165808386184) (lf 101165808386184)) (node (lf 1548349) (lf 9298276011418640646208) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 74772159791112) (lf 843877) (lf 843877)) (lf 8658067521)) (node (node (lf 2214830097) (lf 7896161305839299887120) (lf 2214830097) (lf 2214830097)) (node (lf 47834057990151) (lf 122604942032908) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925227) (lf 6936804515414115024916) (lf 1925227) (lf 1925227)) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 8264898035527627112476) (lf 1400995) (lf 1400995)) (node (lf 50033081278475) (lf 882810540257738772) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639371844329750628) (lf 909818389160312868) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13624254603) (lf 3506545) (lf 13624254603) (lf 13624254603)) (node (lf 129754989936780) (lf 9298023796645367906344) (lf 129754989936780) (lf 129754989936780)) (node (lf 64327135158293) (lf 107764957872176) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641320661) (lf 909820588183650346) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 9150539923744552026166) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057755) (lf 1004423677276291154) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245789) (lf 9002893916859104002108) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537050976269) (lf 8264843985735028801552) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548445) (lf 131956025983066) (lf 1548445) (lf 1548445)) (node (lf 1925283) (lf 882782497342357516) (lf 1925283) (lf 1925283)) (lf 3219847))) (node (node (node (lf 2483134469) (lf 3260741) (lf 2483134469) (lf 2483134469)) (node (lf 96218610196615) (lf 7600923335263932383260) (lf 96218610196615) (lf 96218610196615)) (node (lf 43435743043599) (lf 122607492284452) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927727) (lf 882803388063301668) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940485) (lf 3416479) (lf 9731940485) (lf 9731940485)) (node (lf 35737416622121) (lf 9298122875837170237480) (lf 35737416622121) (lf 35737416622121)) (node (lf 134704470319253) (lf 1004411580500721714) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130803) (lf 909828284765110320) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220741) (lf 12885426211) (lf 1220741) (lf 1220741)) (node (lf 1405189058732695592) (lf 8855364999165921312826) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 123709890928797) (lf 7305541231908302716936) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872510601273245884) (lf 9002956971651933814852) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121508719730829) (lf 7895990169053459496976) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268288241696) (lf 9298239990318203011150) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 990868890010124300) (lf 16443547845) (lf 16443547845)) (lf 3522833))) (node (node (node (lf 9597689991) (lf 3211601) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061861) (lf 8265105201110486532124) (lf 31339370061861) (lf 31339370061861)) (node (lf 62128917192721) (lf 122610311200804) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510795824) (lf 945864778902454308) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13892968591) (lf 954870333050617872) (lf 13892968591) (lf 13892968591)) (node (lf 11289668611578869858322) (lf 8855301942174068244526) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 135804116164807) (lf 891820491177246788) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 1062960569982206000) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10134659209) (lf 16107462768) (lf 10134659209) (lf 10134659209)) (node (lf 33539064487979) (lf 8265069192104676802624) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 74772159692808) (lf 1827031) (lf 1827031)) (lf 2056415)) (node (node (lf 1826977) (lf 9150449830861283524624) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 860268901815189512) (lf 1728707) (lf 1728707)) (node (lf 16711999657) (lf 828743699055116308) (lf 16711999657) (lf 16711999657)) (lf 3227941))) (node (node (node (lf 1122439) (lf 3514795) (lf 1122439) (lf 1122439)) (node (lf 10994736874783047434250) (lf 9297978760649094119464) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361377491) (lf 945860936248999974) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 945847186716229670) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 1116999920441557020) (lf 1204243) (lf 1204243)) (node (lf 16443220147) (lf 9298239972726016966702) (lf 16443220147) (lf 16443220147)) (node (lf 104576584825608357357961242) (lf 1062972120760156228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 9002857882564526833714) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959644179) (lf 981902379597906006) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311901) (lf 123159127523406) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 1098953083654111240) (lf 876647) (lf 876647)) (lf 8657969249)) (node (node (lf 6509830161) (lf 8043744265628499492880) (lf 6509830161) (lf 6509830161)) (node (lf 12027736546106338197510) (lf 882810539720867852) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255266891) (lf 846758099175309332) (lf 8255266891) (lf 8255266891)) (lf 3408175))))) (node (node (node (node (node (lf 90117) (lf 3162419) (lf 90117) (lf 90117)) (node (lf 1319057) (lf 9150593946049359642640) (lf 1319057) (lf 1319057)) (node (lf 15503909063) (lf 1004423672578670604) (lf 15503909063) (lf 15503909063)) (node (lf 15906726059) (lf 7748515297854340235284) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187977) (lf 3178861) (lf 1187977) (lf 1187977)) (node (lf 12550758539) (lf 8855274917277769089064) (lf 12550758539) (lf 12550758539)) (node (lf 8929206034056095482002) (lf 1098983323579875366) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 7453286337776762372134) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570256915) (lf 864783498371137576) (lf 5570256915) (lf 5570256915)) (node (lf 16443220117) (lf 7822284278442500816950) (lf 16443220117) (lf 16443220117)) (node (lf 138003542139083) (lf 1004423676470984774) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084845) (lf 9002920932959310135346) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698127515) (lf 1008926176385433690) (lf 14698127515) (lf 14698127515)) (node (lf 1548475) (lf 119860995244116) (lf 1548475) (lf 1548475)) (node (lf 1892581) (lf 8117414143935113560072) (lf 1892581) (lf 1892581)) (lf 17249050849))) (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 1315106069256880132) (lf 95667980976156) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291233317385788735498) (lf 945837291984273428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177963) (lf 97859890708516) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624500363) (lf 3277173) (lf 13624500363) (lf 13624500363)) (node (lf 25841409253391) (lf 123156577386536) (lf 25841409253391) (lf 25841409253391)) (node (lf 5704818709) (lf 115461539381296) (lf 5704818709) (lf 5704818709)) (node (lf 139104933028053) (lf 6936777505910978658346) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10182981046450943836164) (lf 1080963977066709046) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968418983) (lf 8265006138411358617658) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057749) (lf 1099000918718709842) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224653533) (lf 8117477222917199183932) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736280076) (lf 7084306408210998558736) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 136355548954736) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 7231925394598193938444) (lf 7852630117) (lf 7852630117)) (lf 3211529))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707362447522) (lf 116558702215196) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 113813078204559) (lf 122608700391460) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 882806686598234148) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154255887) (lf 3408255) (lf 3154255887) (lf 3154255887)) (node (lf 62125695688721) (lf 9298275998224501112872) (lf 62125695688721) (lf 62125695688721)) (node (lf 1098999269653364932) (lf 1098983324385181746) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880247) (lf 103359462211632) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 1080969474624847936) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 9298167921729048674362) (lf 12416639145) (lf 12416639145)) (node (lf 9298167940976811344028) (lf 666607514057605128) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1007727)) (node (node (lf 8117414157133615890572) (lf 100065222246416) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595545760) (lf 9150593983432754987092) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1958119) (lf 882786895388770324) (lf 1958119) (lf 1958119)) (lf 3326229))) (node (node (node (lf 11208417415) (lf 3293523) (lf 11208417415) (lf 11208417415)) (node (lf 10920724719606218145800) (lf 6715398561528040243240) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 63228026216531) (lf 134155384815652) (lf 63228026216531) (lf 63228026216531)) (node (lf 17248952557) (lf 1099008059235991588) (lf 17248952557) (lf 17248952557))) (node (node (lf 44531361882121) (lf 819744752848519196) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308953267) (lf 117659421818926) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553853078) (lf 107764957970500) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249018041) (lf 134148203872304) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416360585) (lf 981897979403911246) (lf 12416360585) (lf 12416360585)) (node (lf 94905178124558541550600218) (lf 9298113881832055013440) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095471648) (lf 747672310303211528) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 1958111)) (node (node (lf 1237135) (lf 123154966773776) (lf 1237135) (lf 1237135)) (node (lf 11953940565910645915652) (lf 882810539452432392) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2040037) (lf 1062930883168043028) (lf 2040037) (lf 2040037)) (lf 3211559)))) (node (node (node (node (lf 155655) (lf 3309875) (lf 155655) (lf 155655)) (node (lf 15100813457) (lf 6715371533333206204444) (lf 15100813457) (lf 15100813457)) (node (lf 1630405) (lf 122605478903828) (lf 1630405) (lf 1630405)) (node (lf 16846250155) (lf 1098959680724140052) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3309933) (lf 2885787659) (lf 2885787659)) (node (lf 12684976269) (lf 7600923341861002149928) (lf 12684976269) (lf 12684976269)) (node (lf 7852433491) (lf 1004410480452206634) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867093) (lf 7748542329347709157414) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10403094675) (lf 1008913530189774888) (lf 10403094675) (lf 10403094675)) (node (lf 134153036513428) (lf 116560447045686) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956933029675210) (lf 990902981514461258) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 9003074055346641010738) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111115) (lf 1135030264486920288) (lf 14698111115) (lf 14698111115)) (node (lf 16980091067) (lf 138552693194836) (lf 16980091067) (lf 16980091067)) (node (lf 1876131) (lf 6936642381429482881036) (lf 1876131) (lf 1876131)) (lf 17249018049))) (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 30239724199943) (lf 7822239228152575868956) (lf 30239724199943) (lf 30239724199943)) (node (lf 981897982089117834) (lf 1099000914557960212) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16980517101) (lf 108856349163556) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887580933094851559428) (lf 3424633) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 8265069178910537269288) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045589) (lf 134153237332016) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549861) (lf 97861903990832) (lf 16980549861) (lf 16980549861))) (node (node (lf 14295408787) (lf 927843788759089210) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 116560715481146) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890978005) (lf 1099008066416705644) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104664395965) (lf 8707854098070271393852) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572230797) (lf 8264898028930557345808) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564859) (lf 8265096221399022469198) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 7305757406889440149516) (lf 7852564517) (lf 7852564517)) (lf 3195149))) (node (node (node (lf 13221601413) (lf 3162443) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 131951865233436) (lf 1384489) (lf 1384489)) (node (lf 999912930287337614) (lf 122609103093796) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911023) (lf 1098979471933243428) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 1335363) (lf 9731956871) (lf 9731956871)) (node (lf 62126769446929) (lf 7822257252446690033710) (lf 62126769446929) (lf 62126769446929)) (node (lf 1098999269653250196) (lf 945860937456959544) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9150697582724241866934) (lf 990899676335603760) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1499287) (lf 14228676692) (lf 1499287) (lf 1499287)) (node (lf 16711688377) (lf 117660629778496) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 7231790284410349322248) (lf 1826911) (lf 1826911)) (lf 2105595)) (node (node (lf 221199) (lf 8264979093723850162192) (lf 221199) (lf 221199)) (node (lf 565315) (lf 9298276023513268551766) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 1062930883167944724) (lf 16040911047) (lf 16040911047)) (lf 3522845))) (node (node (node (lf 22541129293829) (lf 3342681) (lf 22541129293829) (lf 22541129293829)) (node (lf 11342766217) (lf 7822203205952626606120) (lf 11342766217) (lf 11342766217)) (node (lf 102158438020455122562727954) (lf 860288695038050342) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 801731996492890150) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907429036952849072140) (lf 13087506460) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 133602945163411) (lf 136351119769646) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120967255) (lf 945863680263340100) (lf 8120967255) (lf 8120967255)) (node (lf 8389615675) (lf 1062970465587003440) (lf 8389615675) (lf 8389615675))) (node (node (lf 101165808402580) (lf 1135020366734786638) (lf 101165808402580) (lf 101165808402580)) (node (lf 9224227824150620029082) (lf 9298167925027583557696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564941984) (lf 882780298319101960) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 8658067577)) (node (node (lf 1826959) (lf 7822347307946563190800) (lf 1826959) (lf 1826959)) (node (lf 1026937276495052932) (lf 860268902083624972) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1974441) (lf 7305712375291212873748) (lf 1974441) (lf 1974441)) (lf 3506473)))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 7822176177757792567324) (lf 352291) (lf 352291)) (node (lf 13289160840) (lf 860285395295158292) (lf 13289160840) (lf 13289160840)) (node (lf 68727060930667) (lf 91262686642212) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9597722763) (lf 3441009) (lf 9597722763) (lf 9597722763)) (node (lf 12617859212) (lf 8265006128515753967656) (lf 12617859212) (lf 12617859212)) (node (lf 51132995624981) (lf 1099000916034355242) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936101522781798484) (lf 828755793683021866) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013756563) (lf 837769597188259894) (lf 12013756563) (lf 12013756563)) (node (lf 65424767508531) (lf 138550679928886) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956382669815962) (lf 122609640030288) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 7305793462074738245692) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537051025421) (lf 6862891436130552741904) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953559197) (lf 136353804124246) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 945832893064970252) (lf 1892515) (lf 1892515)) (lf 9482761497348356702400))) (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952419553314) (lf 8264979100320919928860) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1695823) (lf 122606955348004) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 120952453464100) (lf 7584211023) (lf 7584211023))) (node (node (lf 1206980094371930116) (lf 3219847) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1071961176664260750) (lf 9150539916047970631720) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330785941) (lf 1004406082942500914) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147479) (lf 846777889042399280) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312389) (lf 1008913531397734458) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023607) (lf 136351925076026) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733455517) (lf 630578717843881992) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345000124) (lf 7748542345840383574084) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719763613) (lf 7084333429808762830864) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222010417) (lf 9298122896727891165262) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876165) (lf 7453367388276404027404) (lf 1876165) (lf 1876165)) (lf 3375377))) (node (node (node (lf 2617319431) (lf 3359055) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061863) (lf 8043735265026314502172) (lf 31339370061863) (lf 31339370061863)) (node (lf 62128917192783) (lf 115461539381284) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 1062957271447273508) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13892706443) (lf 10939924496) (lf 13892706443) (lf 13892706443)) (node (lf 11216124835161333628944) (lf 7822284274044454305838) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 7986667591) (lf 945860937725395004) (lf 7986667591) (lf 7986667591)) (node (lf 8121131065) (lf 1062958370958917680) (lf 8121131065) (lf 8121131065))) (node (node (lf 12282159239) (lf 14631329882) (lf 12282159239) (lf 12282159239)) (node (lf 12953526441) (lf 136352327729216) (lf 12953526441) (lf 12953526441)) (node (lf 778319) (lf 74770012209160) (lf 778319) (lf 778319)) (lf 2105535)) (node (node (lf 1319063) (lf 7896071233846752313360) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 122608700391487) (lf 1614019) (lf 1614019)) (node (lf 16712081639) (lf 7231871355800711905300) (lf 16712081639) (lf 16712081639)) (lf 3490079))) (node (node (node (lf 1188972292932182022) (lf 3408225) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 32438747488267) (lf 100066832859176) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361361107) (lf 891817740720455718) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 891803990382477350) (lf 16577896691) (lf 16577896691))) (node (node (lf 87970662170764) (lf 981874339434151964) (lf 87970662170764) (lf 87970662170764)) (node (lf 12416606357) (lf 8855401021365870575662) (lf 12416606357) (lf 12416606357)) (node (lf 1794139) (lf 1004423676336767044) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 7748461271151486107698) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 1080980471888609364) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 116562057658446) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 945830694041813000) (lf 876645) (lf 876645)) (lf 8658034801)) (node (node (lf 4362346525) (lf 8265096187314162008080) (lf 4362346525) (lf 4362346525)) (node (lf 56630151012359) (lf 860278797688422412) (lf 56630151012359) (lf 56630151012359)) (node (lf 7315742795) (lf 7231970434992514236436) (lf 7315742795) (lf 7315742795)) (lf 3260715)))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 9150341751067296202780) (lf 1466531) (lf 1466531)) (node (lf 12175328519692063694914) (lf 1004410478975811604) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441600868458) (lf 91264834125860) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11476787339) (lf 3539313) (lf 11476787339) (lf 11476787339)) (node (lf 129754989936780) (lf 113260972589096) (lf 129754989936780) (lf 129754989936780)) (node (lf 6241820741) (lf 107758515421232) (lf 6241820741) (lf 6241820741)) (node (lf 16712114419) (lf 93463857463338) (lf 16712114419) (lf 16712114419))) (node (node (lf 1220629) (lf 927841589735833654) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 9150593966940080570422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 1062964973599031378) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180253) (lf 7453376421863937851452) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51129237020685) (lf 8855139796094808195088) (lf 51129237020685) (lf 51129237020685)) (node (lf 2072765) (lf 138553095848026) (lf 2072765) (lf 2072765)) (node (lf 1990851) (lf 76971183046668) (lf 1990851) (lf 1990851)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 3293509) (lf 4630618117) (lf 4630618117)) (node (lf 127005338443943) (lf 7822284264148849655836) (lf 127005338443943) (lf 127005338443943)) (node (lf 100948774286038799349235726) (lf 105015708942372) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449731119) (lf 891810587452260388) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537279629) (lf 3506557) (lf 10537279629) (lf 10537279629)) (node (lf 26941189333009) (lf 8265123222106065813544) (lf 26941189333009) (lf 26941189333009)) (node (lf 134705007206597) (lf 1004413779524010034) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130791) (lf 101160438923312) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408773) (lf 12886237248) (lf 14295408773) (lf 14295408773)) (node (lf 12416639145) (lf 9298113878533520130106) (lf 12416639145) (lf 12416639145)) (node (lf 139103322218653) (lf 7453115184498247565320) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056891) (lf 9003002007648207601732) (lf 1056891) (lf 1056891))) (node (node (lf 6936696433977169445004) (lf 8264925050528321617936) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96718788228421268288176160) (lf 8265105231896812109908) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1892455) (lf 747678904554389524) (lf 1892455) (lf 1892455)) (lf 3391763))) (node (node (node (lf 10134560903) (lf 3244369) (lf 10134560903) (lf 10134560903)) (node (lf 26940786647049) (lf 8265123215508996046876) (lf 26940786647049) (lf 26940786647049)) (node (lf 1513271053890756686) (lf 129755190755364) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 111225898279995991998988336) (lf 1098987168514752548) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7600842263877932630150) (lf 1008895936393117712) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11289920813158002606098) (lf 9150449847353957941294) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 118211661586583) (lf 1004411581708681284) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130745) (lf 1098989367538040880) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416376981) (lf 16107724912) (lf 12416376981) (lf 12416376981)) (node (lf 67624059232307) (lf 9298086860234290741312) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827023) (lf 990866690986508296) (lf 1827023) (lf 1827023)) (lf 2056383)) (node (node (lf 1269911) (lf 113259361976336) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 105012487553032) (lf 1613893) (lf 1613893)) (node (lf 1892521) (lf 846758097833033748) (lf 1892521) (lf 1892521)) (lf 3260709))) (node (node (node (lf 9731907717) (lf 3539297) (lf 9731907717) (lf 9731907717)) (node (lf 10994736881380117200906) (lf 7084387486198430908456) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206034056162730178) (lf 1004418176765280294) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880275) (lf 990883183661023270) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 1134996726765027356) (lf 1543675923) (lf 1543675923)) (node (lf 16443138197) (lf 7084387493895012302902) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825608357357895706) (lf 1098986074036666436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 7305793456577180106802) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 1008923975214694486) (lf 6107389979) (lf 6107389979)) (node (lf 1423172670715281436) (lf 131955220676686) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 942183) (lf 9002812823478508863496) (lf 942183) (lf 942183)) (lf 8657969217)) (node (node (lf 6510092321) (lf 8265105194513416765456) (lf 6510092321) (lf 6510092321)) (node (lf 12027736550504384708614) (lf 882782499154460684) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7181262891) (lf 7748479269057321205780) (lf 7181262891) (lf 7181262891)) (lf 3440943))))) (node (node (node (node (node (lf 155653) (lf 3195187) (lf 155653) (lf 155653)) (node (lf 1581217) (lf 9298167898639304491024) (lf 1581217) (lf 1581217)) (node (lf 14430036103) (lf 1098983321835044876) (lf 14430036103) (lf 14430036103)) (node (lf 16040943819) (lf 8117450179329202356244) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342585993) (lf 3195245) (lf 11342585993) (lf 11342585993)) (node (lf 15772115115) (lf 9150422822457658785832) (lf 15772115115) (lf 15772115115)) (node (lf 1744981) (lf 1099000915765919782) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 9002812839971183280166) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570453523) (lf 11275624488) (lf 5570453523) (lf 5570453523)) (node (lf 103366442500244) (lf 8265006136212335362102) (lf 103366442500244) (lf 103366442500244)) (node (lf 121510733373595) (lf 1098987168514957382) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084797) (lf 1098976173398556722) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12550627475) (lf 1080987066810892384) (lf 12550627475) (lf 12550627475)) (node (lf 12685107357) (lf 123159530176596) (lf 12685107357) (lf 12685107357)) (node (lf 1925349) (lf 9002893888271801679880) (lf 1925349) (lf 1925349)) (lf 17249050817))) (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 7822203199355556839452) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 990873288258060308) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484331) (lf 101158828245028) (lf 16980484331) (lf 16980484331))) (node (node (lf 7453250302387237781643) (lf 3309941) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 131952670539816) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852433429) (lf 122609640030256) (lf 7852433429) (lf 7852433429)) (node (lf 16980582645) (lf 9002812842170206535722) (lf 16980582645) (lf 16980582645))) (node (node (lf 1243039678521843716) (lf 864793393975787578) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 7010591510958326464662) (lf 8855301948771138011194) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555767837) (lf 1062972122370768988) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224522429) (lf 990895278289190972) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127663780156267462668) (lf 92368640737296) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516151) (lf 138554572243056) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 9002812825677532119052) (lf 7315693637) (lf 7315693637)) (lf 3293449))) (node (node (node (lf 10000343173) (lf 3260743) (lf 10000343173) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 117658213859356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405532717199) (lf 108864469516324) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 891813885987192868) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 3506559) (lf 5301739535) (lf 5301739535)) (node (lf 35737416572945) (lf 6863008546213539004462) (lf 35737416572945) (lf 35737416572945)) (node (lf 990909030104334484) (lf 1099000916571226162) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781975) (lf 990895278289027120) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 1135012670153392192) (lf 5838921751) (lf 5838921751)) (node (lf 16711622839) (lf 9298276008120105762874) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232520860) (lf 6124985639985762959368) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1007711)) (node (node (lf 270363) (lf 9150404794865009737744) (lf 270363) (lf 270363)) (node (lf 1153027620231151776) (lf 9298167936022699835476) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2023655) (lf 891794094777729044) (lf 2023655) (lf 2023655)) (lf 3375389))) (node (node (node (lf 13356032135) (lf 3342675) (lf 13356032135) (lf 13356032135)) (node (lf 10920724719606218129416) (lf 6862972514117985091624) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 50033618214931) (lf 860280998456541222) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663541484) (lf 765703199339659302) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 44533509398541) (lf 837759151358033948) (lf 44533509398541) (lf 44533509398541)) (node (lf 12550824083) (lf 119858445107246) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 122608700489796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284664) (lf 990907372917112880) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12416458889) (lf 1008919577168183374) (lf 12416458889) (lf 12416458889)) (node (lf 102816351084699) (lf 8855401031261475225664) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345474209) (lf 8117315064743311228936) (lf 141302345474209) (lf 141302345474209)) (lf 1958079)) (node (node (lf 1564823) (lf 131951059927056) (lf 1564823) (lf 1564823)) (node (lf 11953940565910645915652) (lf 1004423672310235144) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876137) (lf 1098959680723877908) (lf 1876137) (lf 1876137)) (lf 3309863)))) (node (node (node (node (lf 155659) (lf 3326259) (lf 155659) (lf 155659)) (node (lf 15101075617) (lf 6862945485923151052828) (lf 15101075617) (lf 15101075617)) (node (lf 13356277897) (lf 860278798225293332) (lf 13356277897) (lf 13356277897)) (node (lf 15772246187) (lf 8117513229723985657876) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 3285391) (lf 5033271307) (lf 5033271307)) (node (lf 15906349227) (lf 7822284270745919422504) (lf 15906349227) (lf 15906349227)) (node (lf 5704933397) (lf 945860936517435434) (lf 5704933397) (lf 5704933397)) (node (lf 112434676557187077582389332) (lf 8117477210822571278374) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013707411) (lf 11678277678) (lf 12013707411) (lf 12013707411)) (node (lf 134153036562580) (lf 123157516910646) (lf 134153036562580) (lf 134153036562580)) (node (lf 8191345281055680184474) (lf 1004423676739420234) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 846777890384609336) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698373275) (lf 1117024659922944112) (lf 14698373275) (lf 14698373275)) (node (lf 1581245) (lf 119861129461846) (lf 1581245) (lf 1581245)) (node (lf 1925351) (lf 76969035464716) (lf 1925351) (lf 1925351)) (lf 17248952545))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 9150404801462079504412) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053955576127045770) (lf 105014500835364) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980484325) (lf 111055640854564) (lf 16980484325) (lf 16980484325))) (node (node (lf 1206973497100812292) (lf 3449251) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 131403384971431) (lf 7896161319033439420456) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 134148203995184) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549845) (lf 945853783786012720) (lf 16980549845) (lf 16980549845))) (node (node (lf 10537312403) (lf 954870335869190202) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 117660227125306) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 5460866824533992112136) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104127525053) (lf 7453376426261984362564) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719730843) (lf 8855193839290336739344) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564855) (lf 8855392031758801862734) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 7748479264659274694668) (lf 6778560549) (lf 6778560549)) (lf 3244301))) (node (node (node (lf 13221666949) (lf 3195211) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 136349911810076) (lf 26940786663461) (lf 26940786663461)) (node (lf 1071978770998050958) (lf 12818448420) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040714415) (lf 990895278289027108) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745239183) (lf 734172510832263184) (lf 11745239183) (lf 11745239183)) (node (lf 11215908654132681310224) (lf 8855274920576303972398) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5839151175) (lf 1098983324787834936) (lf 5839151175) (lf 5839151175)) (node (lf 2039929) (lf 1062957271447273520) (lf 2039929) (lf 2039929))) (node (node (lf 1761431) (lf 14362632278) (lf 1761431) (lf 1761431)) (node (lf 1515689) (lf 119859653066816) (lf 1515689) (lf 1515689)) (node (lf 794719) (lf 666607517010395144) (lf 794719) (lf 794719)) (lf 2105591)) (node (node (lf 188431) (lf 8855274904083629555728) (lf 188431) (lf 188431)) (node (lf 581699) (lf 9150593986731289870426) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 1098959680723779604) (lf 16040911015) (lf 16040911015)) (lf 3359007))) (node (node (node (lf 1188959098322862084) (lf 3391835) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416524425) (lf 8264925063722461151272) (lf 12416524425) (lf 12416524425)) (node (lf 120410953392339) (lf 860290894061338662) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986896947) (lf 828753594659766310) (lf 7986896947) (lf 7986896947))) (node (node (lf 82209907429036952849072136) (lf 927831143905607708) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 133603213598867) (lf 138550143057966) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120967253) (lf 1004418178778546244) (lf 8120967253) (lf 8120967253)) (node (lf 8255135803) (lf 1098999263142838320) (lf 8255135803) (lf 8255135803))) (node (node (lf 101165137297544) (lf 963886881576763476) (lf 101165137297544) (lf 101165137297544)) (node (lf 9224227824150619963546) (lf 9150666030031676768320) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564941984) (lf 891787497708060680) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 8658067569)) (node (node (lf 8191210140627507527822) (lf 8265069165716397735952) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 1004384090159480844) (lf 1630279) (lf 1630279)) (node (lf 2039977) (lf 7748434233061047418900) (lf 2039977) (lf 2039977)) (lf 3162411)))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 7895963154052764991516) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 860288693830090772) (lf 1663051) (lf 1663051)) (node (lf 68727060930661) (lf 828753594659684388) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403029131) (lf 3457393) (lf 10403029131) (lf 10403029131)) (node (lf 15839232170) (lf 8855301938875533361192) (lf 15839232170) (lf 15839232170)) (node (lf 64327135158341) (lf 105015708942384) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250566740) (lf 846770192460939306) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14161240211) (lf 864791194952532022) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 7896134305132256542774) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 122610311200848) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 7748515319844572790844) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537319477269) (lf 7084252365015470014480) (lf 33537319477269) (lf 33537319477269)) (node (lf 16980123837) (lf 138552827412566) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 747674507178983436) (lf 1990891) (lf 1990891)) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 9150422815860589019164) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523139655) (lf 12818186276) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 129749620228132) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940491) (lf 3375485) (lf 9731940491) (lf 9731940491)) (node (lf 1071961176664227982) (lf 8265105207707556298792) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 882810542271004722) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147447) (lf 882806686598234160) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286293) (lf 1080966176089964602) (lf 1286293) (lf 1286293)) (node (lf 66524279136297) (lf 138550948364346) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766813) (lf 6789032397843495747592) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513899808129212) (lf 1062957271447371844) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914386137229) (lf 95667175669776) (lf 103914386137229) (lf 103914386137229)) (node (lf 96716463925156082222497824) (lf 9150593980134220103758) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443613413) (lf 7748515293456293724172) (lf 16443613413) (lf 16443613413)) (lf 3457297))) (node (node (node (lf 4764803079) (lf 3490127) (lf 4764803079) (lf 4764803079)) (node (lf 26940786663433) (lf 8265096193911231774748) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750412305) (lf 122609640030244) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722499121) (lf 1098986069003108388) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11745222791) (lf 13087408144) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 7896071250339426730030) (lf 1466419) (lf 1466419)) (node (lf 5839052823) (lf 1004418178241675324) (lf 5839052823) (lf 5839052823)) (node (lf 13872528070710259515448) (lf 111056043720752) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642887) (lf 15033720928) (lf 14429642887) (lf 14429642887)) (node (lf 16711688377) (lf 138551351017536) (lf 16711688377) (lf 16711688377)) (node (lf 1843423) (lf 828737101985251336) (lf 1843423) (lf 1843423)) (lf 2056439)) (node (node (lf 1319055) (lf 8265006115321614434320) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 107764958093380) (lf 1630403) (lf 1630403)) (node (lf 1974503) (lf 6936741465019331723284) (lf 1974503) (lf 1974503)) (lf 3178789))) (node (node (node (lf 1188972292932182020) (lf 3473761) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 10994520702000933650442) (lf 7822239234749645635624) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120410819158163) (lf 909832139229970470) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846332147) (lf 909818389160394790) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662170760) (lf 1008895937198424092) (lf 87970662170760) (lf 87970662170760)) (node (lf 16443187379) (lf 8265123225404600696878) (lf 16443187379) (lf 16443187379)) (node (lf 51133398278219) (lf 1062957277017636932) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 9002839868166017318962) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 1117009268907638868) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 117661569302606) (lf 68723839311931) (lf 68723839311931)) (node (lf 942181) (lf 990866690986606600) (lf 942181) (lf 942181)) (lf 8658034785)) (node (node (lf 6509830173) (lf 8855391997673941401616) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504854511682) (lf 105012756086796) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742763) (lf 7305757411287486660628) (lf 7315742763) (lf 7315742763)) (lf 3309867)))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 1315073083908046852) (lf 9297915703657241051164) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12175256455500754599946) (lf 891817739512496148) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639378441399517284) (lf 990883183660941348) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624270987) (lf 3178869) (lf 13624270987) (lf 13624270987)) (node (lf 15839232140) (lf 116559507521576) (lf 15839232140) (lf 15839232140)) (node (lf 7852499029) (lf 5369225264) (lf 7852499029) (lf 7852499029)) (node (lf 16980549875) (lf 990885382684278826) (lf 16980549875) (lf 16980549875))) (node (node (lf 1243008891726479364) (lf 981884785264377910) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 93696104730989123407757334) (lf 105565599039546) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605909) (lf 1062972121699680338) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067049149) (lf 7748524327043827548220) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51131384569877) (lf 6420223621556246741008) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091037) (lf 131956428636256) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 990868890009862156) (lf 1990819) (lf 1990819)) (lf 3293443))) (node (node (node (lf 2483200005) (lf 3342661) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360903) (lf 8265006121918684200988) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 105015977410596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 945853783786012708) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537246853) (lf 3539325) (lf 10537246853) (lf 10537246853)) (node (lf 62125695688745) (lf 9298140890235679752232) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510330671253) (lf 122607492530226) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130775) (lf 1062950674377408560) (lf 16712130775) (lf 16712130775))) (node (node (lf 1745045) (lf 13087801408) (lf 1745045) (lf 1745045)) (node (lf 1515703) (lf 8265105217603160948794) (lf 1515703) (lf 1515703)) (node (lf 139103053717661) (lf 8117197971152999383048) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056879) (lf 9003074065242245660740) (lf 1056879) (lf 1056879))) (node (node (lf 8117288054694580748428) (lf 8855220860888101011472) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268019740704) (lf 8265123246295321624660) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449927751) (lf 81367081975828) (lf 7449927751) (lf 7449927751)) (lf 3178773))) (node (node (node (lf 11208302727) (lf 3342673) (lf 11208302727) (lf 11208302727)) (node (lf 31338833158153) (lf 9298140883638609985564) (lf 31338833158153) (lf 31338833158153)) (node (lf 1513262256791076880) (lf 129757338239012) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13577380161132323012656) (lf 945866977925742628) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1187857) (lf 1008913528579162128) (lf 1187857) (lf 1187857)) (node (lf 11289920815357025861650) (lf 9298023799943902789678) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108007568553951430) (lf 909834889686761540) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249018101) (lf 115454224498736) (lf 17249018101) (lf 17249018101))) (node (node (lf 12416376969) (lf 16644595832) (lf 12416376969) (lf 12416376969)) (node (lf 32439015923739) (lf 8265096213702441074752) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 747672308155727880) (lf 1843297) (lf 1843297)) (lf 2023663)) (node (node (lf 1269903) (lf 116557896908816) (lf 1269903) (lf 1269903)) (node (lf 1459221260487139394) (lf 860278797419986952) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16712081637) (lf 882786895388868628) (lf 16712081637) (lf 16712081637)) (lf 3309861))) (node (node (node (lf 11342520453) (lf 3162467) (lf 11342520453) (lf 11342520453)) (node (lf 12550791339) (lf 102265856147496) (lf 12550791339) (lf 12550791339)) (node (lf 8043744303020015894674) (lf 990896932522786854) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880243) (lf 1062940778772693030) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812111379) (lf 783718705078321192) (lf 1812111379) (lf 1812111379)) (node (lf 12685090965) (lf 102266795671606) (lf 12685090965) (lf 12685090965)) (node (lf 121510733439179) (lf 1098986069003329604) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 7748515314347014651954) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361555) (lf 1008923977362178134) (lf 10537361555) (lf 10537361555)) (node (lf 1423205656265465914) (lf 136353267253326) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 942187) (lf 6936804508817045258248) (lf 942187) (lf 942187)) (lf 8657838145)) (node (node (lf 1319069) (lf 8855401004873196158992) (lf 1319069) (lf 1319069)) (node (lf 14430101703) (lf 1004410478438940684) (lf 14430101703) (lf 14430101703)) (node (lf 16040960235) (lf 8707709960891962720276) (lf 16040960235) (lf 16040960235)) (lf 3506479))))) (node (node (node (node (node (lf 286725) (lf 3227955) (lf 286725) (lf 286725)) (node (lf 1843361) (lf 9150666003643397701648) (lf 1843361) (lf 1843361)) (node (lf 127008023109831) (lf 1099000914021089292) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 9002893894868871446548) (lf 16040943787) (lf 16040943787))) (node (node (lf 1384585) (lf 3244397) (lf 1384585) (lf 1384585)) (node (lf 15771984011) (lf 9297996775047603634216) (lf 15771984011) (lf 15771984011)) (node (lf 6241820755) (lf 1004400584847409194) (lf 6241820755) (lf 6241820755)) (node (lf 2007157) (lf 828753596270444582) (lf 2007157) (lf 2007157))) (node (node (lf 82814444134824463330082835) (lf 981877088682983464) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134153036562610) (lf 9298023804341949300790) (lf 134153036562610) (lf 134153036562610)) (node (lf 138003407855819) (lf 1099000917913403462) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 9002956961756329164850) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111123) (lf 1080987068958376032) (lf 14698111123) (lf 14698111123)) (node (lf 16980091067) (lf 131955623329876) (lf 16980091067) (lf 16980091067)) (node (lf 1990885) (lf 990866690986868744) (lf 1990885) (lf 1990885)) (lf 17249018097))) (node (node (node (lf 1597579) (lf 3408193) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 7084369465202851627036) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416439435) (lf 1062954525352886292) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091621) (lf 103358119936036) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155085) (lf 3342709) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 136350717116456) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327672045637) (lf 120959097602096) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641205973) (lf 846774590507466800) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10537312403) (lf 12483584058) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 9150449853951027707962) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 1099000919389798492) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527069) (lf 8117513251714218213436) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736230924) (lf 7822176171160722800656) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516143) (lf 138555109113976) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 7231952416195958210572) (lf 7315693605) (lf 7315693605)) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3293511) (lf 13221568645) (lf 13221568645)) (node (lf 8486322021408760414342) (lf 119857237147676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532684431) (lf 122608834625572) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 101160438923300) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 3539327) (lf 5301985295) (lf 5301985295)) (node (lf 62126769446953) (lf 7084387489496965791790) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098999269653364884) (lf 882810542673657912) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781943) (lf 107757508788272) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237139) (lf 13826023502) (lf 1237139) (lf 1237139)) (node (lf 12953526441) (lf 113262583201856) (lf 12953526441) (lf 12953526441)) (node (lf 1135028616763703452) (lf 666607514862911496) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 974943)) (node (node (lf 270351) (lf 7084387473004291375120) (lf 270351) (lf 270351)) (node (lf 1153027620231119008) (lf 9150593984532266614870) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892551) (lf 81369229459476) (lf 1892551) (lf 1892551)) (lf 3391773))) (node (node (node (lf 7305658333200028598407) (lf 3211609) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 7084333443002902364200) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020456222141603906) (lf 105014500917286) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990771) (lf 6936741474914936373286) (lf 1990771) (lf 1990771))) (node (node (lf 44533509398537) (lf 864780749122306076) (lf 44533509398537) (lf 44533509398537)) (node (lf 16308986035) (lf 123156980039726) (lf 16308986035) (lf 16308986035)) (node (lf 6510272597) (lf 945863679390810175) (lf 6510272597) (lf 6510272597)) (node (lf 2056315) (lf 1062964968028782640) (lf 2056315) (lf 2056315))) (node (node (lf 828750302433935496) (lf 1008919579315667022) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 7010609527555859234970) (lf 8265123235300205346880) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 140752589668572) (lf 801715503818473480) (lf 140752589668572) (lf 140752589668572)) (lf 9445859000902036996286)) (node (node (lf 1826967) (lf 136349106503696) (lf 1826967) (lf 1826967)) (node (lf 15369674949) (lf 1098983321566609416) (lf 15369674949) (lf 15369674949)) (node (lf 2040049) (lf 6789203541226405904404) (lf 2040049) (lf 2040049)) (lf 3375401)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 7084306414808068325404) (lf 303139) (lf 303139)) (node (lf 1630345) (lf 860280997248581652) (lf 1630345) (lf 1630345)) (node (lf 9224444023324234301610) (lf 9002956945263654748180) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885902347) (lf 3375473) (lf 2885902347) (lf 2885902347)) (node (lf 15906201741) (lf 7896071247040891846696) (lf 15906201741) (lf 15906201741)) (node (lf 51132995625029) (lf 1004418177033715754) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250681428) (lf 8707773021182350671910) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14161191059) (lf 13087653934) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 131953610063926) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 1098989372571549770) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 7305793459875714990136) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286173) (lf 1135043458626453624) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 123159664394326) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 828739301008506892) (lf 1990887) (lf 1990887)) (lf 17248952513))) (node (node (node (lf 872488965) (lf 3522881) (lf 872488965) (lf 872488965)) (node (lf 56628540137479) (lf 102265050841116) (lf 56628540137479) (lf 56628540137479)) (node (lf 1053962173196812426) (lf 122606686879780) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399416036) (lf 5369102372) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1206980094371930122) (lf 3539321) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 855780147877691534) (lf 8265096200508301541416) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330785989) (lf 134155384815664) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040563618513108) (lf 990889780730806320) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117108525670547) (lf 963877535123947578) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 123157785346106) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 630578717038575624) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345131228) (lf 7748524331441874059332) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88521223348365) (lf 9150341744470226436112) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564847) (lf 9150539936938691559502) (lf 1564847) (lf 1564847)) (node (lf 1941733) (lf 8117414146134136815628) (lf 1941733) (lf 1941733)) (lf 3293453))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 31338833174565) (lf 138548935098396) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998018190) (lf 6375997476) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855513644349823500462) (lf 891820483057057828) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892722831) (lf 756694357259911184) (lf 13892722831) (lf 13892722831)) (node (lf 11216124835161333678120) (lf 9297996778346138517550) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 7986667603) (lf 882810542942093372) (lf 7986667603) (lf 7986667603)) (node (lf 8121147509) (lf 1098986069003108400) (lf 8121147509) (lf 8121147509))) (node (node (lf 12282159251) (lf 14362894422) (lf 12282159251) (lf 12282159251)) (node (lf 16711622825) (lf 123158187999296) (lf 16711622825) (lf 16711622825)) (node (lf 778331) (lf 9002677715489687502856) (lf 778331) (lf 778331)) (lf 2105583)) (node (node (lf 86441664369572614215221262) (lf 105562780467216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 9298167939321234718810) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 747678905225494548) (lf 16577781959) (lf 16577781959)) (lf 3408159))) (node (node (node (lf 9740061023700435124228) (lf 3490139) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101166412513416) (lf 8855220874082240544808) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092925651) (lf 882810541465698342) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255332403) (lf 846767993437683750) (lf 8255332403) (lf 8255332403))) (node (node (lf 720655664502898824) (lf 954870333855924252) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8929061901273685835922) (lf 8855392014166615818286) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 189122443133012) (lf 990899682979577924) (lf 189122443133012) (lf 189122443133012)) (node (lf 16980599027) (lf 1099008059235991600) (lf 16980599027) (lf 16980599027))) (node (node (lf 101165808402568) (lf 1008922875703066708) (lf 101165808402568) (lf 101165808402568)) (node (lf 9224227823600260169882) (lf 9298239982621621616704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140752589668512) (lf 909801896485978120) (lf 140752589668512) (lf 140752589668512)) (lf 8658067553)) (node (node (lf 1318945) (lf 9298086833846011674640) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 105012755988492) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664420122792) (lf 9002812830075578630164) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3195179)))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 8043537106642709839900) (lf 1368227) (lf 1368227)) (node (lf 58829979639883) (lf 860290892853379092) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314408036) (lf 882796790993436708) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 15839084684) (lf 9150449844055423057960) (lf 15839084684) (lf 15839084684)) (node (lf 46734814781461) (lf 105015977410608) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028083) (lf 882798990016774186) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161436819) (lf 12215148598) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258023) (lf 8265096208204882935862) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817045) (lf 990907379560972370) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245805) (lf 8117450201319434911804) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129505521685) (lf 85771570872336) (lf 51129505521685) (lf 51129505521685)) (node (lf 139101174472861) (lf 123159932829786) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925315) (lf 828739301008605196) (lf 1925315) (lf 1925315)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 100617059377319) (lf 105563585773596) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028197556295) (lf 105015306240036) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960495) (lf 134148203610148) (lf 7449960495) (lf 7449960495))) (node (node (lf 10537246859) (lf 3391869) (lf 10537246859) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 9150548923247225389096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 1004410480989077554) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 891813885987192880) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295474325) (lf 1135009371618508858) (lf 14295474325) (lf 14295474325)) (node (lf 66524816023593) (lf 8265069188806141919290) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103322218709) (lf 7231754255613330292744) (lf 139103322218709) (lf 139103322218709)) (node (lf 9335178535360133824700) (lf 8117513256112264724548) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506572181645) (lf 7822203192758487072784) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268288241712) (lf 9298167932724164952142) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906676933) (lf 9002893890470824935436) (lf 15906676933) (lf 15906676933)) (lf 3490065))) (node (node (node (lf 4765048839) (lf 3178833) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174537) (lf 9298113862040845713436) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434513) (lf 120959097602084) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323242032) (lf 909835981346619428) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 13892706439) (lf 927831143100301328) (lf 13892706439) (lf 13892706439)) (node (lf 32439284424723) (lf 8265006131814288850990) (lf 32439284424723) (lf 32439284424723)) (node (lf 7986667543) (lf 990896933999181884) (lf 7986667543) (lf 7986667543)) (node (lf 16712130805) (lf 990902974870536240) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429905047) (lf 15033983072) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 7896134310629814681664) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 882780298319003656) (lf 1827035) (lf 1827035)) (lf 2056431)) (node (node (lf 1564833) (lf 8855301925681393827856) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 860264503768612872) (lf 1663171) (lf 1663171)) (node (lf 2040039) (lf 801722100888240148) (lf 2040039) (lf 2040039)) (lf 3195173))) (node (node (node (lf 9731907719) (lf 3490145) (lf 9731907719) (lf 9731907719)) (node (lf 10994736881380318601250) (lf 8264961092519480180776) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133604958691475) (lf 105014501179430) (lf 133604958691475) (lf 133604958691475)) (node (lf 16443662547) (lf 91264834207782) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970662154376) (lf 1008913529384468508) (lf 87970662154376) (lf 87970662154376)) (node (lf 12685041813) (lf 9150666020136072118318) (lf 12685041813) (lf 12685041813)) (node (lf 67626206978123) (lf 1062957271447494724) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 7748479285549995622450) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 1135023667417153620) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 119860592590926) (lf 68723570860061) (lf 68723570860061)) (node (lf 827459) (lf 1062924286098276360) (lf 827459) (lf 827459)) (lf 8658034753)) (node (node (lf 4362346513) (lf 9150539902853831098384) (lf 4362346513) (lf 4362346513)) (node (lf 12027664488512300269574) (lf 860288693293219852) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449960523) (lf 7453331363877431509012) (lf 7449960523) (lf 7449960523)) (lf 3359023)))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (node (lf 1315106069458231330) (lf 6862972507520915324956) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 12175328513094792527882) (lf 909832138022010900) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639378441600868452) (lf 93461709930532) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11476885643) (lf 3195253) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 117659019165736) (lf 1433647) (lf 1433647)) (node (lf 6241820693) (lf 12818448432) (lf 6241820693) (lf 6241820693)) (node (lf 16443662549) (lf 1062942977795948586) (lf 16443662549) (lf 16443662549))) (node (node (lf 1243039678521843730) (lf 1008906383028650038) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 101717107957927) (lf 7600923351756606799930) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294557) (lf 1098993765584617535) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719085) (lf 9002902924058358759484) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569869) (lf 6715371526736136437776) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564735) (lf 136354475212896) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 1062926485121531916) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 3162439) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 9150449837458353291292) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 107764957872164) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 1062947375842476068) (lf 16175194343) (lf 16175194343))) (node (node (lf 702640716170477700) (lf 3359103) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622097) (lf 9150593959243499175976) (lf 35737416622097) (lf 35737416622097)) (node (lf 134705007206549) (lf 1004418177570586674) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130743) (lf 1098979471933243440) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312389) (lf 927847087293972544) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 9150548933142830039098) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232520916) (lf 8707493781512778776584) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056863) (lf 9003002015344788996178) (lf 1056863) (lf 1056863))) (node (node (lf 8117414157133615939732) (lf 9150368766067990708240) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 869299194305118368) (lf 9298140914424935563348) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986798663) (lf 801722100888141844) (lf 7986798663) (lf 7986798663)) (lf 3277077))) (node (node (node (lf 11208351879) (lf 3162451) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061833) (lf 9298167905236374257692) (lf 31339370061833) (lf 31339370061833)) (node (lf 1728595) (lf 134153237332004) (lf 1728595) (lf 1728595)) (node (lf 13577380161132188794928) (lf 129749620490276) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 9346855575561) (lf 1080953530431176720) (lf 9346855575561) (lf 9346855575561)) (node (lf 12550856883) (lf 113261375242286) (lf 12550856883) (lf 12550856883)) (node (lf 999917328870719638) (lf 909834883244310596) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956283577) (lf 120952453726256) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10805747849) (lf 16912769148) (lf 10805747849) (lf 10805747849)) (node (lf 67623924949035) (lf 8855392024062220468288) (lf 67623924949035) (lf 67623924949035)) (node (lf 6510321745) (lf 6789149491433807593480) (lf 6510321745) (lf 6510321745)) (lf 2023647)) (node (node (lf 1564827) (lf 117657408552976) (lf 1564827) (lf 1564827)) (node (lf 1459212463387459588) (lf 105012487651336) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1974501) (lf 81369229557780) (lf 1974501) (lf 1974501)) (lf 3326245))) (node (node (node (lf 1122437) (lf 3309923) (lf 1122437) (lf 1122437)) (node (lf 11745452171) (lf 7822257249148155150376) (lf 11745452171) (lf 11745452171)) (node (lf 8929188018558074372242) (lf 1004423674323501094) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315731) (lf 1098969576328527910) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 819747502097350696) (lf 3422724115) (lf 3422724115)) (node (lf 16443220153) (lf 7822257256844736544822) (lf 16443220153) (lf 16443220153)) (node (lf 138003542139091) (lf 1099000917779185732) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 9002893911361545863218) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 1117010368419266646) (lf 10537361547) (lf 10537361547)) (node (lf 1423205656064114716) (lf 138552290541646) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 876579) (lf 7231952413996934955016) (lf 876579) (lf 876579)) (lf 17249050873)) (node (node (lf 12953329821) (lf 9150548910053085855760) (lf 12953329821) (lf 12953329821)) (node (lf 15503843527) (lf 945860934504169484) (lf 15503843527) (lf 15503843527)) (node (lf 16846266603) (lf 9002857866071852417044) (lf 16846266603) (lf 16846266603)) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p24316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf5c216442f87ae10ba240c3d9090113762ac84dc89bf156426f43c187520f021dfc3a9077d144e2ab85128a1f155c287450d8aae1432288c5570a2115a62aa85688acf15542b3456d8aaa15b2827c3d5209d41361a2904ca03f0f6480f439783fe0e5a7bac5591ee93e0e1d68f828643085c1905063809a1302830c5c9048d1f3e3e781ce915b048c7fd83e28fd322b43f44811915a204282fc20301e94176348905b87c620ec452505981fe40ca82bc205078941563e088a4a0a716dc1f55051840e05ba310c6210c4e167a827c0650ba21022068c0d501a200b21f1c3cb07c541361d686bf02960ca22b5c5370ad53d2e0c48f4aa097122c25284a11c0514d637985350e6511fe1ec847e9ba712942508dd2a0930534201504783e60dcc0ba81a0a08b07d443d81a10f9720c43e550438106080c0b350418dea0da281fc4ed09d22ad231fc63f0c7a167a81ec3ad02960c92455c8ad115540ee2e485eea07303dc41950379c0e123479c50358e9a1d543975033879600fc0908ffb07c511fe341847ea0630f641e984c8a05f05fc05b81baa05b1e04315873088071564362840309c540ae103816a88ff045c23f502987ae18342cf50278aaa081c3c1856a86d70eac1b5502583a2076c0b35023821e1202810c05d048d407e2ab855908f5407613e836885b7085416d501b83fa059a56dc2c315b540661ec810f08fd405e37a836a96672d4c526837316653ee61ec847e8f4b21c43d2483f842e172412143c3875208141c883c28fef030c1d286350ef211647dc865d107e1fda80ac0c305510db61d5836ca0270eac37a836c856b0ebc15a5011875207fc1df500f8562403632586470b3d0f7e1e583de9b2f084c045827a8adf1e342b743c78f220f1a69acd351ad2038c6cb4d3581ca039c69a500b8eda1c42804c14d09c11e7e1e785fb0f3e400a803c03b07c940160e881db02d1400e109809104f50f962d283e4907721c441d500183a2076c0b74fff820200f424c8f771ffb3dcc09047c190e21f027fdc83d0f87208c3e14f518ba23d427fcc3a90f2208341e14ff790ea3fd644b88950cb93fce3c8820d07893fc631a83a70586030c1534397872e3fbe3c283c49fdb1dc41dc4feb8a9a1de422c85629fd308241e241af817602dc0d7805f00593f9e1e585a507c13f962d187090c393f8e42687d49fc319ac25280ff02420b6c7efc0f70f793f0e377877f0ecd3cf61058fc28dc71e4479e46db8db61b8c3b34803812209e207bc8b1100503c607b81d501e126ce15e82c713653cf62aa820d0add394e72985ab0b4e3cf2729ce530b46395270bc25b04aa385a0b8ce2904a239c20b6c16d03a605c27eec13d09953f6e08b848286370e9418d4fd98f4620d27ebc03507c101861ea806101b21022175c02d1eae0bac1944fd5813210aa7e9c45908a6276a7e8c8251f9f23043fb4fcd9b7a09446e747c790e622e43e34fcb829a05ba7e4c7790a9a18cc21f8fc78cba3f1641f88528ddf1bc4377859e9f87033407a4fc19c5e39dc1288d70848b085c1224fbf813210b27a8c2171ea13ef61d483c69f7716c437085ee9f7318d411382a8889b156c06c844c9f6f02642174fb58dee11cc2874fb3819a03c27d6c54d03f63eb42b18fb1905a21de43c88769f5f0e941988fad83f60ef20e6c3a5044e18d415481cd06393eae02481090059070e376817b06c107060e081d103853ea62e0805707f53e9e101816e9f4b09447d1c2211f4301bc7cfc7d70f4722cc3d14f9d8c8619927cdc2211f33186c7cbc8870fb13e5601780e301593e4e3cb88329f23083c01c82229f1f17cc30c4f8d831e048a7c5c20f04453e260fe816a9f0f0f8430e8f85906e221e45488869f031c2434947ed9f021fb23cdc79b11461a4a7c1c6c902ae0ca2425c84b1f0322c44194f7f82be05640f64f7d8b5200fc25683e49ef7198c33087669ef3126408081229eef16ac1114f758d92055c2704f738fb61efe44687be9ee3073c43688b90f9d3dbe36b86dd0ecd3db632086649ed7190c15a4f698de6143a7b2c5550add187e1eb8f6486431724134832100c6091a30dc61f0ae6186a7b3c5f30c393d9630680a308593d1637e83688217167c32786750ecd0426085810903d91136326844c85670ebc15947398ab6193422841af835206bc05b81ed02123d1239bc7370e961ce27a2c217017e00b40d481af1e893d8e2ad844c908f21c44234f6188163b427afc7490cba22fc41fc8c1111d2026458884a8f2f1e5c41f4007800e001440444c187a61302710c5f50be63882426c8b10fd91e663cc884c9ebb17d47ae4861829a07b2420c79b10c120261ac866b05b920163cd88088f331e6442047e38fc622cc4024f5d910618723cfc41f0f3e1fd2428c76d0cb913062dc84c107d50abe1d782ae8f3f1e7c42847ef8fc622cc3f747e191621f827adc8070fe322a43f84f5990ea1ed644b87b49eaf054c0a7802c9eab05240a3802c878b0ea41e24f5381860afc0764f5180ca091a7a7c819118222d21ddc3a107753d364fb89f309d627c2110c20f04413d2e3a9874b05060db27a4c2c1059626c27a3c05f1e8b018c0f649bf85820b2c4df4f4380960faa706c489093638326c4c3cb09460f7a696cf431a5a00bc0198d889a5b3d0c6a180391a593d0e0188037007a34ba7a0c1fb0771) (q (ReplayFast.packedGroup 6 0x11b427051098c9a442288bc2af03c60cb288ac7910ad9444e3748712a1ff43fc0d05111973e149c52641c39032070a887c15709c53d663b78f58a21b034415a510b87b20f5c286510981b20ad2883c6b7063544160a286b71fad440e3a5874f0a2207747b15101917a068a87fc7c91039426e0ba86eb2136068a87ec27f056543ee0a68f86a1f30774288506b81b241aa87bc04b20a543561d590d4a1eb011402c802ca1e7077407a420b841615ba878c62b0cc9134641181770dd2073c26884f8a1df1004225507983f641e2064c0c901e543b610590eb8f063d92439c86d10e543a61dd81a321cf1f2441650e5a16a0f8a7e4c633018a3f22871c1d51ec943863ab909c9fd31e3c7f4507d8f0641f27f7c1751fdd437e0be817f005943760a684e2a17f184414e4fef86ee42fa3ddc2091fdd1ed63da87baa1b70fb421f50d98e9a1d5439a50d78d821d9a86ac6f906d6434e33e8766a1a31e3c1e250cf8cd61602866c6fd06d9432e0fe816ea19311b4287875509c1431e379852d0e69404e13e909d03ba404a862c3790ee20eea861c5270ede158a860c175217f1bac1b148618ab2218285ec77121770eec85cc713216f223441341338266049c01650b58fbe20f2859c2810c1d42c67ab832aa15f1bfc28950ad840a42ae1a98fbca15318a42cf50a7817202d401650a58a2614442368548a14711641659078a143052c194509f809202fa32dc6350582196a84ec27d0565196e841889b0cb5426e38988bd8f9622f284cc25101d1425e0bd84faa12b09c414b509383aa078c0b4509182960caa847c3ff0b3d3d667ac8562a11b1724122508b84023d9221ec6330879422637484faa10f169c7c88f970c3942161fe844f0cbf1d7427146598cbe1cf432c508383e642063bd83baa0ff1edc416507d8a7641c283dc77d077541e63be83bb1f633ec42b15077829605aa44dc82f113541d61038f64a0e7082c7b25071840215b2837c6330cb941b632182b2a0d7193415950698c760aa2830cd6b094235e23dcc0ed0f72197282ec841107140de37484f8a03b223443f501583c605ba7acc713111a21ca1e3cfeb1eb203b202dc3a9078d016602c805b03d9403e00787cc9fff171c7f6c5af0bdd3f861028fbc9faf073c43e4fc981d6196c3dcc7b911353ebe320844e9f5b16a482e4fa58b5e40ea7c3c3fd09c53e0606280ec9eef38a42d48e3690f7190c158481f903e21ea0d7c049035d0bae1d682ea9ea70f2c7c34f41842e418270bc3af201d0af610a8fe0839b0af40e64d8980663e924d9d04b206d1fde16487f682e3385c0b848c78b563e02462c3a11f59230e2298fc88ad715542b5479f81221e7a460c3a7202922fe1d7901c91730b244d948b787423fb2459c20f1ffd0f961e583e491630f2c7eb48038bf6200a454c78f0cc9228e01e8f76912f16ac7c548798efa3eba16cc21505b10876107821c877b0e841de42a7874e0a9a13bc21304ed09ee109827a84f3084c13c4423879e108a438c1f71ea5158e2a6856287eb0f341fa43fb879a0fea18ec3a5063908ce1088232846b084411a4231842208c2154c3a70551107e1e7841e843f083c10f4275842609d216ec21505b921be1d08f4087730e841dc43b787420eda1dac3a107690f861e583e0906300fc6c443dd87960f72234c3d108d10fde1e683f687f30f341fc446787a2119a27dc54f09f510f62a9843c905f20c4417481f9062207a3dcc8310f71073e43c81ce8f9321e43e4485590f22152411c87910dd1ede43c87b68fbf208c3ef47b190461ec23d3c8230f4d2036411880c801f21c400747af90e21eba431c87110c5225644b8894820f22e4083488d917222da436c8b910d9206e45c881a8fa723043e9479d91821e72429c8c110a520664608818901f23044074881911a228a434c88d10d120864468820902f223440b485b9152216a427c8a9109d1ffe45487fe8f5b22a43d648679166219a42cc8b310b1205645988148b0322c42c0479591621e5242fc8b110bd1d26463874890ff230c3a4487d918a1d223e9c8bf0e91160643e85808fa322042c047cd90fe16020e7c7d3039d1eee3e881ce8f3b1f340e741078f76041a007c79d001d1e563ca800e8447083c2d18222a0cf013425e83ea86c30e8c1b0436387460d8a27cc54f09f110ee2a9843a887f154c21f441d879e1072210c3cf0841106e1e7841a88d70f442354e0d89463832829c3d320a541061d590409ed3155c7b4456f8aaa15ba1e3c20d078d408610b90209e870f4c7a150098ab24022814c2192051405e1d59016a0470f6481143c386920f0a7f5c1f91fd5400e2fd90029fab0f5c7ea4fdb8d063f6a7dbc3d71f6d3df61e58f7c9f23169c7c841c38746070a7dfc3d71f7d3ea61e68fa89f6b155c7da4f6b875e3daa7a2c3ab1e890ac61d782b0856f0ebc15b44518ab61142832c3d71e85142e2ab850a87d70f4c1f5443187ae10c2215c3d7085510a61eb84288897156c22544498ab61122227c55b089d0c9e1d6832686570eb4195432d875a0cb223dc3d908f50dbe1d5836e86d30eac1b4436787560d9a123c217048d090e10b82428493085c124448387b2120a23ec3d908f9090610b824089cb156427244e38ab2138a270c55909c10c961d6832486530eb419442ef84360bba144c219051110261ea8408885b) (ReplayFast.packedGroup 6 0x46ee25084891a4146e63ee883b236f128c1f151b5991246ce1508c98a3630eac1d78603230d469610f8f5b9f2e1862666c3591eb52f5e5eb8035005e2fe25ebcbe300762f5a3ccc799083d32c666682fb196102c68d280b0a35f165414451ad82020eac1d6916705de19e469051ab81fe040461b916718a546a67ec83e2a34f022c0468c89230233728d2c3ad075e20fc134826b233d468e01a83e31fb201ba8d0c29d0526180c144519f83ca075c0b747ed8fda0f828cec58d0c5d466e1cd862ea3330c348ca830698db010463651978b6a1abc2ca862ea32b0eac1d69193821a0bba8c8c2cb05862b4a8c7c331163146362518c08a31712b482c518980aa01c27dcc677021e12e47dc4c7987560eb41d782410486007463c5187812e0a228c2c1b90529460e04580aca2c701048b18220a3030eac1d7917f8c1a028c1444f678bf6107a641c2cb05862b4260ecc21099a307263ec9cf136a0b044f24c798b1e0bba63bc469108321044224c73827a05a2637c553018e073a007c00f0fb9303600d8248870318047db40b1870230340588c6f0ea6075c641856d18ee013463e81e50ec23d9c1f584b718f213842af8b8f099a102c6394f67816216cc6374c6b8b4e3e2c7cb8f66985b006c05f40b1990631f41c08c0d016230b42538c6a985b30b48bec0410b5a31b28bdc7df1f15320e6168c8318de45b62d6804122d33e2c8b1c7dd10760f82641c38122a63032635cc8306020c0c8b48c6aa2a716cc8334c6da1ca3e2a634c727060d0e068bd838122d92f7627e8fb6870345ec5ee838097e702442fd842097bb31a4616803d22a61f743e0811d0f4a45ec2518c6f06f62fcc0cc8c6d05fe31ac2088bdd04ba458a8bdcc69185a00f47fe9152a2f31f0409051778cce0b728a9cc2d007a3e2c2d68c6f08222f746169153228d45c63ee8f8aa2df3ff47c5516d894a320a640c4ad07c50dee2dc917081630dec61685ad18de02c408d881783ca075c20881688703127c63e437b985a02c401e8f8b0fba1f6c410916f190616c48bb916d102e0dec1c0839b18d90dee2428c2d007a3e2c3ec888706f631b40cc8bf31e86128c637437b8e5232041bd861ca2db1f048b65177985a02c401e8f8b0fba1f046348701102e04828b9c3771639205e8b78c830b6230b4058803d1f161f6c40b87dd0f8231a424284a318de04747a19172a2eb19dc357517397e612142d880b1185a066463682ff18d612342518c7918de19dc35786cd067209742088bdca2e312ec7a1516f985a02c401e8f8b0fba1f0425280b122db45b4634c10101fe31e48b38c68a2db30b48b5c03d0241459e1d583ad212b045c34182ee98eb18043174c678b663d0a058c0b1181931960539094816331d40588303190630b42d582fd18d63e2c3ed881718ca319c12c833898cb02c41818c8305fa1b4c63540b1985a0eac1d680b118d20bcc17d810d18d6320c17785ab0cce319463a8f8b0fb622048b2c6d30d2131d66168033008231d45ee4c6587560eb408682ef0d0631e417d848b19050dee2fa916518c902c61bd816318ce30b40588c810b4e31ac12c821f0fb2221c14a91650c32195463b40b198da0dec16a8c2d07560ebc1d4916b051e180c5f98c67051200e4044916722da1f743d78163060e02c40cf837718fa1c9c5aa516d985a3e2c10e85ab04b2320c1808c6aa2d731b48b58c649eb7000c002827b1eb60b728b5c35922cf0eac1d48b1c98eb1044637437b98ce30b45ee81e903ae0ea412d837b17e603bc070916b13450dee6168bdd0066096c10e87db10421f544268c6d03d2075c024916718ca0d641bd9003031e31d404c80f5017d459e6368c2d17ba00cc12d821d0fb2221c1d583af07520a3c04b8c810512169c8b2858d0b0a45ac8b3916f22da29ea8b7ca990c2e1a9432885eea2db0ea41bb870d141e06dc63e5167990231b43ad87530752459c641516b869a09ba8b4cc6d0766319a82ac3330242415434851678e621c2454c516587560ebc2f885f30512028c63a4d978bea365a3d6c7ad0fb1458e03a80e318ed4586043816ea2bf00f48aec1211ee608828adc671020a11a28accf8b0d22455e44087daa2ab19ac348515384b6319a811c677204545461a8813d02d5453e1d186eb0fa5453602090b587ba42d4110514b8432085c15850ad8f1e42b2869c68121a545263758712a1fb00b406890fca28f00f410e514585660ad4140823b0b3d450e0a68168877f08141df514180e23e7c110513f831a1bfc287513d8f121b9289dc78920e101ee03d8077005941fe83f83bca27305d4375836087270e4c1e251378d6e051418e51358a4e068a899c6870615426e293909aa26316b41f1512f86961e2c7de509b86ee426a896cf57005a0b84194512b85ca0daa104c209068e44aa7d5c09704323eaa5e2c5210a3e2f12895c38d077d44a60ab84e4822b05f40dd4111822a04440f650c1955229f48608a10a24f0e341e2439187221eea892c181070a06ea5d7c2010a7215a24fbcbaf08aa27da891c13702d1448632680d9089d441e0a29106a23f0d8c88d83baa23b0d8c88dc81b104d41ee0fd907aa12f1bb484b4ff193ce2e7c22c8ba29f9307dc7f8877b1f9e20941de48138ef207e47e4431b828a1adc0e78813063508f606a823d05691ed6095813b005903ae3da80eaa233))) (q (ReplayFast.packedGroup 6 0xeac1d683a9144328a4580837315f922b62508c5e8bb3126c62b42cf986e02c41888bef0eb6077c16785750b4a16a462d8c5f1442302445685d918a612fc0828c570a1e0b6c1c0880b1892218c27a846a944303fc01f81211fbe0b6a167cc37059e30240588311144204146298c4d115a28ac62f832f0ea6075c1d687610966315c2b686e50da6157c58d4a21981202c41888a2118be2c642ec4a2181620c445104b198972314c33882db20720f72515c32f0ea60eb43b085d918be1b943698b188bb30eac1d683a90bb1288633582db01ee22748b248ad87560eb41d484b90bb32c0c57f8303026a30f41b98a2a859f0b3c5f74535846615ec16d42cf986a313461b80b106221d943a983ad059e316c3328655161d0b3e08d832f05220c12118d167059e14d461f8bef18a608c462f82fb05ea0be46048c3b187a2f8424b85d9186222b461a80b107560ebc1d482a107662b1c5698a2106ee1ab456e48ad981200fc0c788ac959300fc1d583a907c620f441b87c3110e048c30e880186f245ca2ecc03f07560ea48d891bf18b630d42f883b307c620f441b87c3110e048c8b9861c84630b3c8b3853517de30fc118919518120eac1d682ef01f2314c24a90328463459c62984950cd216548df8c310462316c4008ac90d26227442f846b09e63edc62480910bf61762564d16718a612542ca91bf18620ba42cd80b107560ebc61a8291054230f43858c5715920244624838117b20dd41bc8acb0a66287a5ecc3ab075e0ea45638ad306ee14cc5104ac981620a841e5821b04220eac1d783a915922b1c1bb8a21036e02dc05e8c09005a00fc091804f0f2a1ef2564c0b105420ecc1ba8379187609d417987f518121f0401f812291430eac1d783a915a20dd45644801a2ce46ac60482f305ee30ec61e8595237e30c46298495238230d22ecc84d237e30c42ec80b0846316548df8c3122ce314c24a8669016217d4118800d2356302417b8c3d0e121a4c44e884d0bb3176413c42318b2a46fc61885f522ce314c24a86690462302417b8c3d0fcb1c2434988a1110e3f92118d16718a612543348bd9114a1a4c08d8595237e30c4174859b22ce314c10d80b103ca075c3848707187a315c17881b9187630d415087e50462010c0b347e5a37e30c42fa808904f22f643fa4231816246fc61882a104a600fc24a8669005a013c05f8bd901ba1f94400823120aa0b325ecc83b1ef917661508c348aef1f8411a4535859e14d42d48c3e8a6b0b3c8b383ab075a30fc62f867905de0bec07c8c531812125c01f85a50aea15dc058821117de316c8d88c3102421ef442f846b09e60e0462480910f2a014c02b8bdb081e3112167d16701620b3c2d685ab19d233ec17a82fb198e3064127803d17c2451c3ee87c105a7123409042cfa2ce02c416782d300822f642ec8bff17d6125c29a8c0505ea46f45fb453585a60b3c5ec85d917d6459c5ff80410a6a02c41268bf48bb330740588c210d9a1764646824d19460bd46554c8d894645322ecc04122ce0eac1d684ad0bb208843ee87db0f822204348866705de03e47c68cd28bb301040588211049a17644514c218082459c0588c21090a125c25484ad1a42345c2d8867905ea1abc66587010e4e093c1108d1b0fb2221c30e85f10bea46fc6464c219842328c8a64cd3802a008c05f4ca3a1ca02c2640c3e31f0a1862610c04118422f848b74c2187560eb4610866705de03e48194c218082459c0588c2105e2320412688b3194532061d583a9044214d43ee87db19a61f0444081250d260ddc1bc8a7a9843010412590b4983b459c6108c1d182a0bd4614849518220104058824d21692f9e004823097b30b4c1678bd917ce30768b38c210162093c02082210fba20ec24483e297cf02c45ec824f05a6010411087dd107632042518be101620104127915c97c303e48d64afb86ee2bea5ecc2d3059e46ec06e804122ce2f640418be117ce12b485a4be785ea03748b380b11a4230745f34be18162332c5f08c1d892e468a29ac53504412f668b381e50ec2308460a82f5185212548e18bd904da13842648aad081e30728e1d16718420bd4614849501ba02c48d1c053234546ee058824d182202c412691bb19560bd464a51bb8162093402091671f16176629a8ca285a70b3c8b380b117f233a460c803d0bb20b4c29a82211963093464c4535893204047fe42d381ba00f40588cfb05ea0be46638ccf049e08843ec87ff1932338c1d982d319ea14d48d88c8885a7195416945d9807a459c674810101620eac1d68c99049a08843ee87c10bb2322404b91bf0b2a0bbc00a80bf031e123409145d981623264126803d22ce33a411087d5109a084413882a110063374459809907ae32648b3821b0eb60eac0ef83ad075e0ea467d82f90b6219e417a8ccf052a0bbc66383810c0200541d9850f0b3e02fc53387270bb214cc35742cf81620bec8ca85950b0e0bcc17b8cb117f2331c024824f043e1f543ec884d0ffe46fc6448ccf01620b3c06e8c990a6b0a841d982cc859f32648df8c89199e02c4108875305420ecc14a8803059e33743288381013218bc29a80bea1cb09341278c9499630bcc17d916705aa46ec658804121ca225a8e0c0b1075e0ea41d982a1027a2b4a658c041016246f465842cf85420b3a8dfc3ab075e461a8dec24f2169) (q (ReplayFast.packedGroup 6 0x128c67f8bff19d9407e0fa81a09fc710d45bd4c939a22314c6494aaf8cd60b6a556c4cd22b5295655684eb155d294e5298a54975b2eb45e0845513e9228e10788a31fc6200a2a1c1bb0a85405e7b9916a978715542ad8bc3010627da169c10105a53fde24b83e29feb455c1104fe5836e1502133c26720413f7e02991409fb71e5c7d44fbd89622ffa3e5c7cb0e9136260298d889f1b029c14b4c05886a332a395c31118e112ce2598c048a7f15542ab84bb0a7e1caa7bcc04d20a531fe63f904f1a0534de5ff84891a3134862aa85570a3e14945cb4d1b8aae156c7ea4d178aaa155c393854497ef15f4210472b86f615540ec81e10aae418c5fb453f8e5614fa665c0570b820fe2427c84f0cdd32c625a8bfe99471efc41c83de991b16dc8334c818aaa155c29f4c538aae156c218c0a30c1a10c221bc439086e3f5a626c43f0e7a158a60ec2cb183931162ac855717dd30c60a081be93e311544f84c298ab2277c2ac855b185211545ba4c298aaa15645c74c218ab2156c5ba4c1d8ef618cc0fb84571827304c1de4c178ef211647fb8fea982b1dec1db4c139fea20aa607c48509123004602c5590aae11f25ffc677203d2fde0dd854088fb043c23e4bef87b23f6a300c5570ab610a630084288e2b1dbc38a4a5394ae14645294beb8dfe06341b64be78ee21ba485d4be18be62f662d28c8097ab08141aa8fbc96330e1c80b4aff86860caa578c05704692b3e2e4866c95970e642a34a2583323de250fc20f114522b62c68244913b18342174821852e0a741c18288901b023405647e38306144a337c08d0be6107a336c31f048d14d67fe8f9086ff1d543a682dd8d561cc216cc6c9225108ce01c80331a6d08b608282dd0a6a3e2a0d1c03d06b203fc13d87f3109a20143ea82dd0aea3e2a0cec24d044106560209130824708b40918195090a45f2091c195090a08b411880b1196a2fe460c81230622331c0ce81a3007a08c465a80ff22dd068e2d582ff19f5067665a80b11832048c07f803d199e06747c585730aea169c67a91b119120d648a382dd044e201c3f88276833b32d460c80ff007a12147fe4123816232c407f803d0cda33ec0d18ccf043a03fc24287d50fba03dc3e082db024619c40ce8ce9096233ba0d1c03d01fe02c41bf8232832b08b40ca82d9034519b62d5866b04420b6c29ac0f70fa908ce29a87d5044215d42b882db0fc608ca29ac7e101ee14d21bfc28b2369068e5fc828b191208c465a8c1901fe0dc40588211075e0ea4337866d06fe203456982ff19f60a441cc839b114633d45128af10faa07cc38380f7034520361458c89236602c2336cc1903ca075c252866c8cdf07940eb866b0cdb33ec30bc2ff02d50dfe0f281d702d50b660ca822d04620b648be880d22fa0dfc2518617094230a230bc5ad008202c417f82911f1630546138c110faa0c4412785f5054221343f08be704f10e7e0f990e886ff0a2c2518c0e83470b6c16e831106ba068c87388b686fb16b40208f8a832b08b40ca8ccf182e01042d691b9016208841268c96832b08b40ca8bf905b32fac02085ad23723e2a0cac22d0462227460c803d196a2f54182830b06fa0dfc67a85a71f161f543ee87db0fb2213407b87c1110e065464491bf0b0a16545654195904203fc05883590bea065416c8277044e22b21bfd1b10b6a32241ac8c9901fe02c41d583af049a0a848a38a650faa0d3c07b91770d5d0df660c80b10756075c0ef83af0e020df467a91b10e4e322467781bf06b206748d98a1e86fb00f45ea85a71f161f543ed87d9109a03dc4108887032a32248df85f10c39065607f80b1073e0d642fa827704f60b741be837f05b2185c15282a3011e19b4337877b032a0c547eb489d808216b4182830b1f161f7441d889d236e304a44ec0410b5a3e2c3ec88870faa03dc426917d0946227460791b1237e309c2f885850b2a18743808acb8dc21aba44ec359113a09dc13a857d115f003416e489d913a02c2456c3ab075204741bc834d14f522761508c10901b128c60947e5877a0b3e41788ae845b08c461f8bef059e22b461e8c3b186e08b4604830118be16a433584a1101a30c48d891bf18b617c43f2486591022222406cc3b0602317c250866b0b5230f41ac880d000a04146298b1907560ea43858c57036e12cc5188379164120361ac866b05ba202c40380f710c61fc444e86930e121c2c62d8c57200631241c084f309fa11ac629422d987a30dc08d830b045a063c01f80ff0946048c3de87bf01ee20e44328c3106b20b742ba83e28fa30b7440687d0845b128c1164ac98eee0ef2116c0ff187a02c41d583af10ca30c41ac822d0ce2314c61a82a11596287c258819d18ad13d63088294845b30f407f886518620d6401f83cb016208441d583ad075e0b744058807101a1f043f884f50246400c629819d1892315c27e84b107023edc57f8acb18b617c411685a50fa121968d891bf18b617c42d28ac889eb30f441e886508d62b3c27a83e518b513d627987270702315c27a8c48959f02c41d583af07520f9462d91b1186230d41ac82a1159e287c1bc8ac6915b08c461f82cf187630dc45682fd05fe302462f85a920b12c6682d8692915b0bf417f85d9981212b462f42cf97de0b3c8c68c3701620c442ec88ac945716142ca86ae8bb317640db8303187a) (ReplayFast.packedGroup 6 0x16ac2d68ece940f18b45034f3d801640ca739cecf094a37725b7c6690d252d16180816895ef1aac57b42dd8eae1d3c39882dd15ef1a7431f473580aa014c73946838d062bda2e1c03d1a95165e2d290328217169c11040858b4a394a040c5eb0e9e02043ab810b0c8e19348f5839b24822d14398873501763efc1ec86ad010a3cf48798b6e821702042cb8a070b86042a05cc51b1705020604080b9010a3eca327c77b077903362d69162817302048f5864b017202d414780cd047248d40428b42810318ac2fe80810b86474c327489b913642025a1c3d507a6104a519cb4306ea0de45194b4396860dcc52f525d822e132292dc39b04fa0b9c8205259814e0a4a92bc6e902ee148427c48bd917a1c4a92ac2ef0615494e13e83830529320e3258b450d3a320a91ac39b0eae1d740168c830d3a0ba4185810f0d092d161cd87570e9e1cc4503869d2019207e861881f1fdd29860c39234946b29841ba8379146929865308373168948be239854895f31d943b18607051248bc04d81ec95ab2be41658ad49b5336a40708d80a4a3086414940af815e1f724cac5872491264e4c9899506ee271a927c5370e654936174830a96d71ddc5b55219808602fa8c8d21916a9264e1ba837913252bbe8c88aef16bd2be656a82bf15f12bbe15f8aeea49727444fa82c1136d49262fe862ea4570e0c1b64c838bfa31f6316859e96df144c2a04b6d8eae48ac3158a070c7d2d961fe910e95ef045c2404af3a48e0a5256ec2f702d92b6e1cc81350619274e4e98c7c95ab2dbc1618adc940f0e6c16e49fd88b22d42085c7650eae1d8c3a7875d07360a5439882190d3a42ec303810a93a7320c5a882bf15d126e64fe89d3137127f64fe82c3057e2d924fecad505962bca4e9c9d3058227f24dfca07137e2db415f8af6937f26fc56d4a07940e26fc4ec52018eba480485d5247812e02fa922c017004a02fa616c011185947763ab875d23b9490e2f991a4a4830e6c14e4b6b8ed62daa91fc5b50c5d48f61cc829ca45f027c917523b8eee0ee22cbc3d50b2d2c8e51e8b2306ee2daa91cc375145d44468888ba6a46f1ab439945cb8b96102291ad2350a25165e1eb8597019e112a91ac51108ea1522919c75705160dac9174fa380663e8a918c0331f433e8410e522f8c0e0a22916c4b1090148ae1cd869d2059484e0e99212a43b19e490e522984320a5a913c36b05111f1e0fa87c6a44b14845cb52238b4a46f22cbc5910b2d10b6302842ca443025404981eca347468c4d252159eaa48540164fa7a0be078c7d350f383a243ca90fc3d907a6130a90ed1f70991486e0ee836e865b050c19652198a422d328ddc38505ce46ea547c4eb151d445e10c82170436445a90bc2e302a5358e6b1825b1c3548460439210a42b04a40b351ef867a47ba0a9c329064e054c122521383c603d28ecc52923b148461a691faa41f04d40b6520d8d4a1b922cbc5970c9d482e10b821b064d48268a786eb06ee22d438852078b8617ba902c529240744e41bb817521fd48061fe91e6a177192485d51ff85ce0daa8fec181163147ee09e816ca3f30f641ea84dca3ef086c1ec86830b3d197e0e9865ea3eb0cf485051f385c60ca28f8c3510dc947be17190a0a3db1d3c3ae869b067e1b928f5c219042e03328f4c2d50d09479e23784dca3cb081c2b751e38d161c428f0c0db03d9477e0fa8994a3ab138c8ea84dca3bb144c0ed84e4a3b71ba40bb91d98e2222f645e81a0a3af2b9c22a8ade82af055c19651a38aba468a7f0c3491fc141168228562a3ab05442404fb183b60cb2437c77d1f6221ba18ec8110639474e067905ea3a306340c28480a39f055c19551cd808208822bbc5770fa92bc62e08af0a22707cc1bc88b6a20321b441347ad8072460c3d68220834f05dc8809112834b06940e281a685bb1d5c3a782dc8f8f149c86187c7034d472e256917ca393413c03082aea38f018c1234d5184be094c6a851c5974613ac5c851c381fe403a8e0c06504891fbe7a88412846b1fbc11a51bf8f2e0fea57fc0311aad203611b832a816708dc57f40af8f5e2032001c0b3000602ba8dec03500de3f6445851bb83020daa066c0cd055d46e607f8aaea36f161c2c1831f0cda007417751b582fa04620d7c217035d46962d391a4845b19c41164535807214d287ed14b21f9451680691448637154418d42eb8b360baa7a9c5a51ea53fde01f8ff6a36700ec1f0481388ae204a89ac1f52269196e3bd865aa2cb12848b250e98b8643a28d8c039044146b601e8220944b00dc5124c6f874e31ba5e2c51b17893f261658fc8a14707e485149458b5a25125ffc48517fd2bfe0a58afe84670104119513986ee44e2862c1f32189430e0fa90c2a357081c7e550078796401a401c2131005408e19a86b5039921be3be886e897312e481143c38f0a0f0a4a2c04107c123ee4a291ab126e0dcc47d51ab86ea0de44724945924a25141bb88e6a3472a6c22a8aa2a2ef022c8b7c5f504f145962d483e2a2bb13f4217510f8d92443a1c9c5c30b8a1d9a0ffc1ff072544c604b8093056544a60c1850ea24708042b4511583fa448a874c5fd0b5e167a21dc0c508aa10ea872c0b104a209345ef50bb8c8a167a85ac7571ec523163be88c4a0ab031422b8633087d0836106911497ab1e2c5ea50398c66305a5ffc48d094a)))) (q (q (ReplayFast.packedGroup 6 0x33ac611447388ce42e466f841b0aa21534239847507aa0ff420083ff12f62eec37d84c30992362428a85310a66046c5e48a590a12109c3da45098aa215344bd81c917f63d8c59e875d217647a4901447588e642e42a6855122c511ce23390b919be106c2a585510a9a0f648ee8413253a25ec5dd847508e642ec224844f084e142427e81d503d243d426551dda17215442a6912387fa2e3a233d0b919be106c2a8854d07a6448c8ee846707fa10044bd8bbb08ea11cc1f4802d2176109c0698f6288cf0f4c2a8854d253a25ec5dd847508e60fa425790bb184a113c2138466a53b11e4236896f216947762a8854d2172102c8b1c4dd171d448e41a841b19be42e422e840b18471124225875d03c63e1c620445d890a0fac026849d08ba13f4252848b184533c602683ea830f061c0164ceb894212742458cf109fa33aa87cc35102d9439e3bf91f0a17315342a98b78a16b42ec224844f084a078c949859ea15f076c0f190b50a2536260ee84430a25137626f84dd03c61d742274d05a1720ee267bc55319ed33f687383b8837b06f42cf4cdf99be2e362a78551171915ae3c1856a99bf154c6568cdf07fa33de2a78b7699bf154c2a78cdf1eca1d343a78cf709c5337e2a9854f03a60754271875d19bd33de0f18cdf889e2dda656c54d0a9e2e5a64dc44908961d74630c1e309c931062a8854d171d3096224844b0eae43e25fdc18d215d22165c98b950d162e02434d1dd08911bee37b86fb0b3d216e3208f6290af028421746c18b8a1b042cf45a196fe1a2c5be44ef8096026405f446781ae00b222ec4a51849106e2d9841a88b714bc891441b8b5e168427788350aa6153467b845d0836215c42d845a88371614404885f0836337c5ee846719d51176277845d17f52176369915888bb13bc67b85530a9a21a422e885d0fbe3e44620486989de31822d0c4ef106a16bc67b8cf10e0e326c2a9854d0caa221422d44ef906a168425083dd107221a42a8854d09dd119e334854f0aa2119a630c0e519352fa604c802c88cf122c233485b8caa326a41bc09301323d8a20dc5530a9e17cc20d483598c22fa42a9854d106a210c42d8d8908b920d66308be9106a33f42a98551106d318641a841119f920de2058836821f043c01648598f1a159a41bcd0500aa0fda41accad18c216b42a9854d128a20dc41a885908ba0b248b148378aa6153441b4d8981ce32b20bcc0e71b11023e426808f04f605e43ca529b8ce20b6a3c2c78507814a662f98420833b16b40ce402f805e01ba94bc52706f2428a437c1fb10dd42a631190a8913b028c44e5295840e15a27a3cf4704914a4e36284e2a2b316ac8ac50ff82ea43fc7f740d581aa091a948c67f0cf61d9a41bc945106e116a7a7c76b0dd63fbc7a78710906f216c41b50698cea19cc3b3413f825a04fc06840c7818e41a235dc6bb0d72167a63ec62518f903b60fb80eca51f052c10386bf209a0d140b582fb22794a360fb80c50ef618cc22b87b8a5170d14848528987fa3e1c0f1844e81db41fc07652878596193a942c5d70bc61bba54ac77f0e5d29be1fe9120837b00942174075837a029c09140738d7a138a000c075000201ca4d6c7890acd26764ce8a6f135a0afc54a524b9dda126c7674aef95de492a6d0c0e31b41267694282cb05822672942ca670586268a941c7890ad94a068a5802d01a2017415a511f842e0ada58dc1f7077504767b9811c90372c6c7658eed095a37823fcc30d060a19e417743638baa177c3774299814e0a62153c7570e9619920e3c5dd0ba61bba0e2c77b0c6a071415381c70396447a0e2c7f91f9e206c4128363038a42027d0c207024b1e247b2411f81c23e82002c125000a047a93fc5af0b1a17fc36d85ee801f083c1288053001e087293ec25b23dd2d6e08080ff1df928361ba8a0c963f028c8bf912b005928e651c8b1f06ee2d6a591ca0f15320ddc53d4a3394662c8a93dcac10a42286293cc5a5236549a61419268810b18440424b6b8eea2daa8f9c6c323e5479e36091e68ad7081c2b55165806a45928f7c5a7236141ce3c49072a39f1b0c8f751bb8df246ea8e0c6c9239d1f462e891c089a3153c2684215842a1f428bcc10122f129ce539927b24f22d4a93dc331066e2c4293cc335160149de7c283dca4eb3afc7128eb5094245f2739ce730942128c6f25271a4e22842939cb5116620dcc525527194fa0dcc544525ba4b64032937c15d03d9383e717917d1d8d02060418080936726cc82584a30912383a8abd1570d2949b602e8244a4d71d5c3ae84e503b6143a7edcfdb106549a60c4922aa0b716a401f84ad20b61a5258dcb1b1bca129c6ee4b1b895612a4767488590b2221430d4a75866629d2540c17702ea2a02582cb0506620cdc58d526786e62cba2e6c5cd048529ce5538a89066629ca932c0ff0a692c165b48335160929de5498a7706662afa7b3c0911ecd48ce246849f1e7d020604080f0a1e7015c8075043970e2e142298b72816b096c91840818eae0204321839b0c5640b48799213016a499414a923305f6410a932c2f524660a52931c25d1ab9497e1018168a46b040424b90328103020450392350d4a481a91aca0724be48d2930d17d1ad5497e3a7875d23e148d60409206a3a70c3418f830a9f7f00cc0368f9f1f153ece2d58eee848b17341224f779eee) (q (ReplayFast.packedGroup 6 0x8c1478bf9046a0dc41d687f9193202c461f824d007208d4663821d0fba1ebc1d983ab075e19cc8bf8cdd011a0dc41d683a9059a02ac0cf8cef04ea32d41888afb01620eb41d482d5062231a458342cd8d4e326213ac3ab075a425417d919519d233ec333848b10b903be64c80b1187e093411a83ab075e0ea413a8c8922fe0a3c66e8bf9011a00e40778cc707660b3456340ef97f23264058824d01de02c41268039059b087435387d90ffe1f743d782cd06e602aa077cbf919320eac0f481d7075e29941368be301de03844d84275993202c461f824d06e20eac1d683af04e20a4c0538231024632d41ac8ac50622331c1808cfb0b5619ac10f87d5109a03dc4578274846b32640588ccf051a3224339823517c6014c12a829117f22f5c2228c3e846b3264667828d0ce63224058829117f230fc11a8039049a3374401884d0faa0872353c0e519c508d68c08c3f0072469c0588c99046a015c34cc40f19b108d664480b10ce6093411a467381620a84644464b867a424230bc6a521cd15de19882271cd915962fa861c8a9f290c5c58527170903d607a8c588a0f1a44432861883d7084487940f5a2da33cc2058d030a0e159468d8d0d1a2a03d42ad8fe31a2a07ac3398d2483d701a48b68cf30aca345468d8d0d03ce076487b840b1a0610d461084cd1a3212dc0b440f5a2da33cc0f5855903b2153c2d58d27082232c420585eb17ca345465480f51a32340c12d80e7099a26a22a7c5771a2a185c5f280330a9e08843ee87a500de039c6544617a2da192a2bbd16d19e610442bb8be48acb300c01c8d150aca33cc2d6861707c620f43d88699015a460c0468c9118a634322b2c5650a0d1a660728ca88ce71954654464b882233ca30bc485094234dc693457784b632a22b2cc03007232a412d80e10aee343404680ad0a9e15922bbc5570ab6314c64887ad0b4e10a469245658f561e8c037454f8ab2156c029805518fd141e2088be48a0b16ac7fa8b6e8933040424c866908d511d6020803f1b7d116e02580be888b022c11ac4450ae615c411a8278888b088420d87d50af2213413c441b8aee0882100c183040214bc0df40eb818603aa203c6a70d32167a0e4c3af0c961d9a0c5c3030c2d033e0c580cf19ed062e20d85b1080e116c28286e3019e106c3a2855303921cfc2a8818b0cea19dc2838b5714a211d4295844488eb2ecc5d486870a520de47d08bb1239e11d41998b148a0f106c3398677201114163c1852d0acd062e20d8407040e3d942b481250e4214ac35741878316061a272c04317d111060fe8168880f42e4067c40708ba310422084070f061e24067841b252a14ac2614441971a117420340cf819e11045c644758e2242dc91d40cf88ea101c3a5841b0cee033c28781db0e9a15442a684e1171d11d6203874b083619dc06784458a1e07442b440cf8882033c62043bba16e0eea067c441080e106c39085150e9e15443c687910a5e1114890844f019e26e45ca8b9108361a1c3a281c90e7e15445228b4b06f20eec85b900a888b101c20d878d0aca19dc2ce859b0b1e1d4c3a7874b0a9636247b18505084e07b47aa813900fe05b41a68fba8883101c20d86770e9e1d341fe8c61089d101e20d897b080e19dc22083fd1935101e20d85b1080d110627284450fca25ea203c97b09ca141c23a84410a961534203896f08da1682283c3d907ae0f544344407a176101c85a86fb0b3e10947b181e90a0e1d9a272c44512f611d4220841b0a9e15344428bbc888b11d4656897b088a0ff4612444592f611d4220854d15ea077422284e50eaa29642874af592f611d4220854d07fa113c9358a5988da2e12500d147007a03fc7fe497b988211d62b3897b08ea14ac5c6447592f6110423a497b9eca074c0ea9084910b12c42d047e589fa1682220d07508811d1e33a8677225111062208c4088cf063437f836a888f0d541e04441888207540f1844708ce3d942a7854d179a191635e8f8688cf111c22080d9019e078c0ea848508361a1c3a3854f03921cfc2a686cd08ce280457a83fd0b623e1c26e867309721abc0b583c3065e2d9c36a82bf0fc9119e8718440888f110422384e50c8a141c22484250d8a106c2a685b108cd20d616786d48c8b111c22084e509ba141e3aa84d91b1113960f481e30a961d9c1fe84e50a0e1122223c44103c61d7422384e28a13162c2ce86ae898716c435744418836110426185090cee16861fe84dc8a131d7424283fd23a9110622084c387fa113a239d0690cee19cc0f284e088cf0f5c33b84fd0b3e159c4aa4441883616c420d84410cee1d748fc86450c92119c2cf44418eba13742708441215d119e2a6846703a63d944aa44678eba3e1a20dc46720ea337c233841b0e9a130c239855316e6119c23987830f1220d42a985a0898714ac88c81d30ad111ce20d845d8e9e1d3494444078b1e164c20390b48837119c2a8841b08ba1e245c9445da0ea119a20dc46719be106c41a85530aa211cc261868b0a12159c7b2852d03aa2ecc22e8f628a1320d4261868b08ce15443c18b9488bb117467544c38aa615445ba847308ce337c20d855108ea14ac90f85670ad2440c0e881d5084a3ed4227894d211d11d62a88b8088e71b342338cdf106a15443a785670a5a14ac44244678aa2153485c9123217220d466f846708e6) (ReplayFast.packedGroup 6 0x289477e42d384ba0f82015c2d3140e0dc4818802b06120cbc1cc839b07060e344778977125a00840f988b7223644e2015d031140e0e6c17883710b3600ac1eb83d9070a14541ea83d905b2052c4b6816b0406081c10288d912e2008485184eb12e6179c4ba438585de2fec1c2854685a7281c18182ff05f20f4c1ec8cf519ee133423a8e391b4637a4778803916b60b4c3de885f08d215d48af82591d5111d667a84751946379c6df87a91bad328e65182d299ef0f4c1ea8efb1c7637ac23a85ad1fee3fec1694cf587a60f6477e8e3d1de61ea47564a0787b2281c24484a319ea0c0c17c8dec99eb281c250848907a60f644d982f71e0d281e1e983d919ea26cc17b83d307b2281c77e4cf587a60f6418182f91bd2123477e484b8b5a4732337c4352366212c3374cf3827a1322677c3d907a633ae09e84c48f1700cc2d38f5b04410f063c583c09163169445849478c6a18cc487c90f199e251a674c7550e961b92671c77f2419135e43e84cf09ae3dc427c4cdf8ee61ee606284570c660b243dc438f871e0d24808493d877e24f21a5c34b1ff133763c78f9c903f115440f452f8a5e32b266cc377229100860158021004e00642c84ccf8c9a0f541eb80d908a1331e1ea83d9196b053426f4cb18c821122656c18322151ce606c8738995307f409a81be823f0b7c08f4c9b868a41da64ccf5122112d765ae82c513e532464ee82c5169132264f182c5169d13ee2948a4882f705ec27d4c7f9fde446c8894c1998322a92634c7230e361d9a5c6cb8d15a20aec4e74c4997c23122630c78f1fc123f647e89a498b306ec0c091a086830d048e04c4d86ea4522620d0a50a8930fe2fe85ff0ecd30962758a9e91fb2a2415f8a68919f240c46782bf11f9308e91091e09843160c8ce4c198ca22e9c16589a493a30b1c4e84c03a01a167c30182b2962b2c544f34be985fa0a72216d109085a2fa25fcc2c7058a27925d3c9cf174e2a225f4c61f05611e263c4908a97cb0a0414a4b1fa2fe0e0c58f46978d2e1a842cf4be3871a0a725afc12902d52ac60ea816a93eb27d45af8ab097b72f6c6f984a11bfd2f6e25184a51e312f5e884861e96bf0b145af4bc985920b2c5464ab789da139c55b4ad39c0e127470243bf86920efa4dbc9b705760ae44e849b795a60b144db4a6194c2151256cc03b01ca460a52cc5a9231526f62ca8a58917322e456c89bc9767250c16488d0974f0b245a84b8d858a0ae44da4b75969e13b45a44b67969e2d5e2758b4a95b30aec15c89d6937b26f41628ad8877f0e341df42e185c23e0a59ec0931ec52c564f184ed13b92c1e1c68784933f268c199899e95f70a7457ac09705292bc63158294958b12348bc47a984b20f862d6914c815b00ec04580ad0f521ec4426883d04f215cc1f045cb8c82172a557cee309423b1a532c455018a3132531c14b238d055e364815694b30a0470b48ad80a622b210fc21f209d22b612b8070885710bc21588ac94a30a7c8bb45038c12140c21745dd8bba1aea215c89d20d610aa512c4cd1df5281e2458efe8f9f091c41f805f0565041e08387ce936319a48ac49a989fa12021a1c20702960d0c8b0497b8d7e4a2a4b7c52511890d4e1a983be834f14840d348af837e0dec0dd48a189fa12e2117c0f7042219ac07f85810f2a08bc55748858ab2435a439c0a7226921a686982ee90cb161c31747f9940e496a3f2c4cb22ba13222dcc5b907d5043e022810e8fc3127c24e8de48f5b02c45ed825518691c3e0eb81e502d11a2634486150e1d158e3b881770a420e7a27dc56310e613ea3d5c373210605d488e44478f16111a3c2c78f07811d1637c91fe8e7f0e543c246a783b606ea34cc24f04a235a2339d2631cd9164649e893b005915de3b88777174d0416082929a86571d74936832a888b0ae42bb43b3846248a2192c5af0c5e0b362c685850bdd09d62c885890bdd08d62c9858b0bdd08c62cc858b0c5d08ae10c911e843f3dd47a8411f8d7e0ca2077c2e1064902be043816c81573264058811f17c6095407780ab015e048c14a82fd043d047e115821f04da047a10fc0ab19ea30fc2d380af052a03bc0918231196a32242fa8c990ce602c46638311043e1f54181884d01ee33ec13c800d155d047e05580af052a03bc0918231196a326433980b1075a0ebc531831105fa331a077c0af01563e32057cc3f193203bc5fc80af01c22f8c115811f015633d405891ef0faa1f845788698815f02bc115cc990162093461f411f993202c41d683a9023e0ae40cfc2271601047e1d783ab22fe33740558cf501de2fe42f98c99015e0b0c61f85a71eb647ba057c0ef17f20ebc1d5917f19ba02ac67a8c3f23de00e405740ef815633d41d783ab22fe33742f980a70516333c61f812301de3264058824d015633d42d3821f0fb2221c1d583a9234a1874160870d19de06dc8b98a3681df32640588c3f049a0a2c66780ab19ea169c10f87d9110e0ebc1d5917f19ba17cc450861c815708d464c83ab075e03bc3398603051e0a245fc819f187e00e4058824d043a1f543ee87c10f5e09d465a80ab02c62f8c029811e81570ebc1d5867322fe337404683cf06e202c410881d7075a0ea460c902f033203fc0558795057e08ac513427587560eb484a82f505e633a467d8a251831067e1d583af193203bc33986030512))) (q (q (ReplayFast.packedGroup 6 0x269a0dccba717f230620c9c77b182504de2d7862e820f1a643394103902a1f5a015c7570e6500861f78465201d00666638107003200844d689568043006494a802b020e008421b897080570064677402180320f4c1ec802119d625b2010c02b11e200642cd858907ae0f64242810312fa0834103856d00424a0c3b4874b0f0607cc4bf850b13021abc4bc83790a521a2c91991da8207121401588f100320f4c1ec841d0a4a04dc0c98f3709423cfc18182fb02063c9a0c9c02b090a23c42928137083a00641e9848909163cec18182fb02063c5a09bc01907a60f640d0402b80320f4c1ec8cad005604dc89d819312f225b44be8517026a06867068e05091a3cda0c9c135003244ec65683d307b2064c2738e0d13061184701849f1e6d064e015894a826f00ac00c894f084604d409b929512e104de21180190b3616241e983d909d226cc4c490270d5d00ae00c83d307b204dc2624027890e380a00cc3c9198e253c015847509a2261c00c83d307aa09d200cc027003217b4485819311ba02fc0d082d9038615441eb83d9037206ac23584471242008435b877b03ee0cc41de8829104a20443e991070dce0b543f1836b13061bb449944d1998e041e4a784eb09ce041c4ae44758bce0f244ab8cc7129e13ac4ae43c987921e2423a4107820e252a1e4c3c90056009c00c8193017d0f26663894f0a720f244ae44cf9c4a033475a44758056009c00c9073017d11ae0db81b1193510e60fe81bb03b605aa211c4e709d625d220ec96d09da25fa1a5c77b0582197216cc6330c6a259c667891083430b2c49e402b83420b642a8802b05aa255c27384eb1296257482689190d6e1ea41a585e712b50d2e4ab89610ede251c1a584230a890d2e28a83d307ae0f645fd8533125223ac904868719e506860e1838505b247944b0802b05aa064c46a895b128e1db421c89530dd210742a885150342252c29c88eb03e205dc26884d683430e1416c91e512c200ac16a819311aa256c4a3876d0872254c37485510a2a1214274854712ba0684826834b12320dc435b901d201510e620e855107ae0f645fd852b0a5e24a44a588eb074605d437584e903e2257482691051231107606280c3121d0e1610390ea83870e8449e410386e2111c010837913021a941a883068057331c4a7810300560e1421c81c311d614f44b041c3820600ac1c28439038623dc08384eb11f1070e0158103070a10e40e18701090a04dc20e90310d5225720e1c43911d614540fe8533026e255c4a9903103761dbc374868703021c4449481c3116910e64ab84e7129510de2748988884705043549030883b13ac4b8898b026e07f40dd81db030205ac499834906ea00821c2c475070a0f26274894a870b2574475834b840e0d4409a86a7205506861e983d9026a412a083c3d307b21aa4679410382060b6427481070342252a13ac413010e09d20d0c10305b213a401588ef12e600ec1ef883d0f860d2c28a85370a5625844a9876b02ee04f40d041078696040c16c84e90056041c0cc894b0a6e258409e837920620e1401082f51ff10d2e08182d909d6255a0d0c6e920620684343871111760484411810109f10b66663894e8327020c5a14103998e253c081802b03263fcc1038fa100420de4875898e8327040c015819312ba1aa416c41a187aa0f640d042d98a5614dc1e983d90992046c16c834b00410b664a9817712c21ba428a81f30ee242fc45e419392e6064c4a541a19bea13346fd419387b2064a081ccc700560f64081894f034225cc4a58193832612242508ef71bf60bec79441a1831e0f5c1ec82d912ea111c0108373034224b216cc18f07ae0f642738989088e00841b9893303432fec2a0419387a60f6424684a31e29040e663851507ae0f6446c810312fa25e40fa8bfb0a6224bc4c086eb22721dbc1bb92031032046c45a90310d0e1c42081c8d9090a00ac4ab8103020f0f4c1ec8107099a364c8be8db4820f0f4c1ea8db122fa3642081c48507a60f541eb83d90206041c0c9917d1e661334796419387aa0f5c1ec8e57099a3972083c199090a0f4c1ea8107099a064c25f8dc522fa38020c9c4cd090a0f4c1ea81931c9e0b647984193811a0f5401d83df1066202421085730afa3eb46368e5a820f12141e983d507b2068425f81071cb245f47974107811a06640c981f50aa20f6426984d5020e1dbc1e4803b22fa0f7c73088331f5a20245fb43c9811a0f4c1ec8e5119ce3ce401c8705112e45643ea857d101210dc211410787a60f640838e511e7200e42d59157112d041e046855107920f6401d83df106620e44048881084210742b9857d0afe0fc421c868d0f2a347c08341a183320f4c1ec8e0322fa3722081c1f5090a14541ea83d9116e02344b9803b07be20cc41c880910be22042109299083a15cc2be85f70bf2040c78e84351eb21a34794895d0d462582081c1f50aa2121428a84cd099e11ac6688101020606846fa87c5097e1f4c78f876f0d1925ce1e983d507b23c542668f1291df0f541ec8dab099a36b246cc4f3031e1ea42a248b787aa0f5c1ec8f1b099a3c823d4c3d307b225743518cf288eb14e447544698dd21dc4388438587aa0f646f684cd1bd50b6601c89b0805700ac503813d07aa0f6417b8cc712da0b641c284cd22fa38f21c2d17d1c750b661e983d507b2) (ReplayFast.packedGroup 6 0x1c10c82950c5624ec0c1837311d1060e07682191d2a0b044ac4181843608640039041124d05ce18c81ce801f00cc0074007800e086414a858b0b3217ac31740cb869a0c1205dc0ed0436085c10c8ea31d4e0a847404007800e47940c04007800e02ec065895f06ea249a05dc0bb019707fc49d40bb92be07fc06581a301da085c3b8818f105a209c3db888d02e6241492880a711d202ec0c188db018607dc0748e6f04a2389a0c1c5231292145428c8951030607f461841a381da0a7c15c88cf24a202ec470418f8436085c1db907b065e08c448441738ee2001c10c817309ea1c4a0b9c6eb124d032e00381ff01da063c47d895f02e6032c0e58175124a240449881a30572149c4168825104e1f247e7888d034a1d0c15482270456244a0d2c77101da086c10c84750e221844343829b014e069c0d240cb83fe001c4af8173019620b40d1893a834f046c18541a381da08643b881f3218a0ae492882951202242405386112135032e3e481ff000e063c47d895f02e60864065894124b244d2065c7c9043608640d190c5104e223406589310a4e44d480f80a702360a6c30891330e29032e3e480cb034703b415c925110e62422065c0cb0a4e25520b9c173030308642974173831e082c1e940cba18a209c446877102ea08646268299073d001e4af821b04320d9c0c0835906ae07fc076821702e6069c1af822706de239c15c9251019611147098e651cd6400c2fd809103461fcc4268dcf100a1f5418080071cfd032e00c80ed0572032c113859d0b16166410b85930a5a06f406583570b3a086c014821704323a3c70c8e691d061c3438485a70bea3a34748822d245a3a2a296c3811ce9001e00388968a1315bc2a2436f83fe05cc1bc893a845b19c4666822c86bf24541bc88e2834f240c1bc88e082e707fc076835f02e6089c0d3435f843608641b3818106d21b9c1ac80cb01da245448e88ff11c60ae40f9852106bd05ce0ff8173034f086c10c83670302032c481890711c21dc40f981a686bf158c14c90bc82e707fc1ab80cb043608641b483670302085c73381d102e61d2c076835f11ce23cc15c877106620edc416882510463f3c063836f0f3e42221b7c5150a3215b447a435f8432086c1b486e703fe03b41af836f127611d615c81f321790dbe065852112a10d7e10c84f483ff0e440ff43598436085c10c836906ce1d547d841ff83fe086c1838305088e14240a0878506b107fe1a381ff0b16164c22385ee8533184414c43598b16166410c862f248a0a6a0ffc78f03fe0f4a118c331207a247a115c33d0436085c81e4073829a01ca076c90d046203b48f5858906de115423a88de81db243407691eb11a503b611580ed121a085c10c914b055e1d3c0ea8359224e240a1acc34d042e0c5e043826e845708c42a6890d0a5a085c10c877d045617dc165835920f60d7c8a582af0eba18c40609117062e246a1acc90d045617dc165821b04323aac1ac8e9a8bef11d44ac422b921a08c4115821b042e08648a5887b055e1d5c90d893486df14b410b821910f625a2115c77d0a5a086c165822b20f241ec1af892b0196258c28d851911da47f44b5435f90562254165906e845714b410c8371045624ac9288295014e1844409423184622434296896501da242423a89850c66154c10d8217043247ac8a582af11b616243ae874f0eae03040ee81d5222e0dbc48f8931062e42ac4a04317874a086c10b821905961dec0fb8eab1d3639dc1ae831586be0c5418b8fd688eb085c10c887a81db243410b821910f603b21cec39d195103b6486852d23d617e4076858911be11544b440ed921a086410b82af03aa092c11a912f0bf224348a5875d222e086410b82af018247ac23a88df1286248c162877d06623f0403480ec88eb17e448691eb0ef211d41638bb288eb085c4868219055e03048f58fc11c5e39dc034824f08ea03b42fb45f9921a47ac12582310a5a085c4b2898511b60b242c48fc100d208d45ea928d128117de118890d0a5a234449f89410ef207e43dc459b818a03b223ac231121a14b446d88d708ea23422c4c231121a14b42cd858911b5166e118890d0a5a116422b89648b13114c46b457f8a4e41e229dc177073d08ae10d821906ce0da40ee8757045514de1ba8b1a8a5b0364326822a8463086410b890d055e452c0ea874f10f647ac11892450ada14b429b83b28a5b24348f58217043221ec8a5874f055e0754118856d248a14ec29683b28a7724348f58217043221ec8a5874f055e0754118856d248a151c91482190e5a0a4a118c74f20e214ec11883b3043246120d3c219052a0a4c30880a7034d15ce10c8af08a6708641c89245052514c610b8e6e872308641c88fe90a5f08c414a43d5827a0c22065c18d07a9032610d8219070e410203dc77701d901de00c8203019601dc03d90a70191032e00c80f120be032c85344f9858e11d226bc0190ff113561cc830c89a317241359020898b0064942447583f6114c319819288d7026484f4465a07e2952230c7e11bc110de76e8ee31bbe22cc71741eb8b8207aa211c4a109163cda20ec49d0936121c79c43d98a3e14a42928bce87af07d40f981f113a90f5610d82190dfe0dba1e9d24524a10f2645c899c85b3144c28686f30a9109d600c81e301a6035c0b7810f02d5070e4fa8bc913a2)) (q (ReplayFast.packedGroup 6 0x2eea25fccdb0e0a013c67f83b3099a0fbc1f891c30659078639587510aaa15643af855b17522eac27591f11785013e16b80f503ce15540ec85570a7e013c5fe81e102d612fc7f241e18a7e1cac0b18c1b17fe310c16b80f51f7a33b4080916b0f7a217c2078cdb155a0bd465b404f85ae03d47de853f19da078425f8c1b020200dc242866b07a2079c0ec816b02421ef4621885f041e1e54027848505ae03d47de853f19da1cac2078cdb155a015c37f41e185ae03d47de853f19da1cac0f3875f03c2306c2078cdb05f6058c35d832910161344423868d18e1078629f82d701ea046c05381e70aaa07640f085570f4e062c2a18cf88f4f14fc5ff82d701ea3ef467681010a6b14d4621466b811a022c335479f980a10d442788428a871c9c2a1472b8f3e0b5c07a81e70aaa07642ab872b02d11e7e0f381d918e51e2e20985c70bdd1e262c385ee8f0b0b5c07a8c550966302a3baccd5188a32ca3acc2d701ea2ffc3ac8cff185612242598d228eb32ffc16b80f50942122c60d84b319d91cb601982511fbd1cae09a85408e2b0cdc51a45dd8f4e1772389c2d7190203d2388cc45190d1c161e583cd19b51bfe65b8c710df709a456746ef988a331236ecfd90bb914fe16b853f01e91b0655b8abe8d7733240f3875f065232dc268872b02091416019825d0a091a9e2ac855b0813171c20446a3899a1a34420915a8d33096c3c5469797de340228cc519142d1a362668fa88ce730bc62e8c4718862fc462a9007099a3f6a338c03922b119ae6708c53191518fe2ac855719762fbc68446398ab2155c6608bef1a3918de19b918e8397072c5d5439d997632f421a8cb885af0b5c1cd83990c6d0b5e16b851503b207841ce8c310c6d0e763ac8751246d0b5e28a81e105ae0e742aa85570c722e5c5d0851d170918e631c85230a2e2e6a31ccb8b0a322e0a31bc5550aae18863108ba1172e148452446218b22293c28c8a468b23146c2938b9a85af155c16b80b98b22149405c4591948e145c52145518f4a17721d9c6690cd60cb66768c45196d0b5e2aa8a490aaa34845c242738f0243c210ac09f02ca49ba0e5c45508ae2f020abc13d21f103b63c0862b09f21992067c2bf058a29b205dc0d301ae0e42014c4b71ef1003e00780ed11a60aec31f80070436085c014838d07060e6449b88c9124a239486288251f9e08ac4898445044e02ec17e8e6b1c26230473f8dcf0b5618e431b82148053001c1cc88e90052234c003838d0732055c00780ed05760dc40e592290c22033c37590bd0a2a149c914863f0766255433185668397001c1cc924482e7363484c8d9482af07dc0f888e6801f003c067c0070736257a007c00f01da234c15f8029800e0e34310400f91a6003c4824025905622543b6863508b21972007c5eb01da030c0038371043600a400f8025042e005c465895907320e341c186350eda23a42c8892703e2420c37581750f5609cc4168825105e1edc7e78819118244e40b98551019e072c4a68871001e055c16b891682e71bac07683a70436085c8a781cf065a05cc3a4432d8d620cb448b466f88da137a32dcbf310123d7231fc39b000d1886014801f004a005c2c8407583be075c03a461b863205a22fcc5e30bae0c520c6c18d0dfe44fc23f836a8b7b07f481281ba87f7035c0164387867a41da1bfc3870b320a141bf831482ef05dc81b910122250f1e22c81f9078d0fde37483fb07ee16f421a887f10da42222fbc5c9042e16c436e8f6f20d2182c18a45dd806201c200cc019163d167e00c8c028b3b006434b4599803231f22c9c0192219162e00c8c828b1300642ee4573803226f2087c019021d101e00c840689cb0064272456d80321bea2b1c0190d81061e00c81868a9b006494045378032437a0e3c019038d14ce00c86ba827f006409f4531803242c21b1c01906c514be00c90a88a5b006457b42dd80320b7227cc01916d913d600c920088eb006490a4473803242ea223c01921d1108e00c90fc87a700648a2439f803244b2099c01902650e4600c87b486df00647d5435f803240321aec0190c410d6600c863e835f00640d7435780323f0a1a5c0190ddd0c6e00c8f56863300647aa402d803200b218ac0190b3d0bae383861a842b03fc3358214834f161c0d342a98ee214da152c33709f10a8e24e8422854318d41a542998b4a19ba12bc38b202508c61268698845b1564239419d808206720d1c59d0345047e19f811e841743943d641ff8072225a0a7c1f7250d03be0a780ee83eb033c65041cb819e313a068c019053e03b406841bd83ea41120d3c58f243906961d2831a83471b0c175418fa0d64722065c1071c26389412b8d5281770bfc003c0070ae602ec10d800701961a9409a830a819708d405d821b026a032a05dc3d3000e43b405d41818f06431a05dc533127602ec4748373030102ee1158917030202ec1e980dd12760e4446940bb817614c407682c1031e25620c1d07b1fa20aa205dc1830346069c05d80ed05460a942a68007074e08641ae831515e206920d3c1fb03f207d44738391119906963be87750ef2250c223898c834708ac0c1821b0432001c82080ed074e085c49888f5123e05d405d83d3052a0e440c786111282261432d81f30ef618d416080cf1cde0a8c18a418f8ae6001a0c1c00703061eec1e941838302) (ReplayFast.packedGroup 6 0x794271470585fe132a232c7550c1e1b620f0c46503c1153600d854c8dff0e440b4454d80221532362c8850d8a0c52377c455168d1b7e4f5845313e51b6e25184a5093e3cea36cc6c70d860c52368c6d90dbe0b52360c60306291aee84a84c882cf07540f1853502cd1a9e0fe81ba8853001c3c083630e610c8e11280b1073a0c8c21483148d331a943bf87308a9b00742a6469783ba07540df41b1951e2a5a0d5c1b1035607b2349c269207519ce1f9839d061519ae3c7905685db0bb418a432d8a660cb231fc2e7060d18e60b2815d03d91806086802c8bef0d2c39745bf87560b941fb802c8b1b0c647c44581a02e451a079c1d703d203ca2bdc74d0eba19922bcc58d05110ae64dd82b913a915862d591ac85d7221c175455ba27e45fa2acc6552485101e20380f4813b028404e83b28aaf391c75d824d1d0d155612982591c35152e2b685108a871334080866918ee1a32283c2f1053906260c48185005906a612d80cc80b301240ac815f07ee141c05f81a900b114fe1d6814b03d914d6094813901a1141e00783f7009204cc05f44f1968a05ba25fc0d1056d12ce031805f03d9125e04f81ec8007000c2fb42158006085222fc003184510a60018c3e883f000c63443f9800621a20e4c00303910fde001922087eb000c94843f3800641a21f7c0031e8d0f76001927e8767000c7bf439380060e4a1cec00321a50dbe001836e8223000c088437d8006435202cc00300b106be00181ae86af000c36d432d80060d5a16dc0031edd0b5e0018f7a8213000c08442d580061d9a0f6c00303d907863608ab2820b1dac8f140f783e60dcc67e904681eb14cc372408b8caa1a62006cb190d5d000e16b80f50e56000c1ed808b001a03dc053803b081e078416a86111816311c2598299020a3f9c62586731066314c0ec884d14a230ca16ac1e118ba07842ad872b001a03dc2078003011600ec2ab8429020a311c3c28c4b07be1334046843510661e5c40483f50af2107a0f0c0030b5a03dc01d916881ef003400180f703c2303c5f641e1800607848b6800d1815078616b80f50aae15542428fe4820b003400184890f0903de16a81e1001a000c07b85a50b52302c16b80f5036e0b5c07a8c5d1a2e318a07bc72b081e346c021800d0116000c3b182db09a207641878c471896302c3c283dd086a20cc07b8809020a3d9c61c8c33021a025c2a642db8e56103c6178c471a36022c0018c4b07ba3e4c60242d583c22fc2006c003001a125c01f8ca2801b1cac2078003007e022c1ed82d701ea0b542d28fe71066202419682db1f7a340468484350be6107c0068bff20650b6e1968003007e0b547f3883306fa344469182db0ddd0cb6001803f01160b547f3883d0f620df420a8d1b065a324c6038ad9195d0cb668d8c53000600fc04582d51fce20f43d882d701ea3ef46478c0115b2329216ac37d05ae03d416a832d073a3ef43008d1c85ab0df400182d51a46311466282db106620c216dc0ff01160df4395840f1a0e10d43cb80f7101230141fb8c8507660b6a16ac72b081e022c16b80f51f7a340468e843507e620cc3cb880907ee0b541f78cbe87ef15f42bd83f887e70b5c07a8727000600fc1ef84850e250fbe07f872b081e3404045879701ee301416d8c7b07670c3c268439d85ae03d41968fbd1a110df61f783f7000616a401f84ad07c620f43ef883305aa0fcc1be8c3885ab20243cb855b0e56103c04585590aae086c16a8bef0c72340421485af0c7e0e7460283b318f6180c26885c905c60c521cec08b0ab2155c31f8f67073a10d434b43f9883e00241fc43f787e6117c1f783f688bf000c2d4803f095a0f8c41c88810d2615f47a943f785ae03d42aa85570e021c243ba83990a890fce52c800287df000c2d4923487671c44647432d8aae156c69584291a21079e01d8fac83c345f400141d980ba09ac846408b8006022c8be8c5082ef0de4437408b80060f6c16b80f50eb212247de8d12809f2df44f38455173d000e00184110e5500de7cb8f8e80071cac03c80030d4e336a001c08b0006013c3ac8cff07661d443af81e109e221ac43387c3113e1a3c8f88037009e1d6416b81e70aaa15640ec8557178e2f3409e84cd183605ac1978349000a05dc5b441e1806e013c3ac8cff0e561b4c66481630992306c672845f086a0cb467080ff0c02346c67c853517f9022e39580870106000c01b804f0eb233fc03481e70aaa07642ad89ed1556454409e8bb50992306c0b583870da61b4422f8349065a2d6420784d101fe07dc1628cdb18e20ef4665882910921fa43e1916b04c9000e027875919fe0ecc39580030d9a103c66d8ce50116114c21a8ce118a618046458cf90b4617d4283408b8e561d44027875f081e336c37286cd0eb233fc1d9833f09a231c4665884511021a442d58c428007013c3ac872b0ab6103c3828cdb19ca15840418003185213ac5be4003809e33fc1d98bd305ae15642a5855708a6115421a8ce118a6180468d8c8b19f22ff410985a30bea1864441888b111221343cb85810f5e22046cb85bf07e60fbc001869302ea0fdc4fc403799ca1cac2078037009e1d6467f872b0ea21d7c66486e50da62f0a01bc04f19fe336c3ac81e1086a33843008cf90b46346c5fe8c531916022c2fa82130e5615542ac81631836020c01b84bf13e2))))) (q (q (q (ReplayFast.packedGroup 6 0x47040f789150f7229dc3d685270cca1d343a5845d21ba10140168afb24d20dc448b8297014e468c3e3491784e217f453e491583aa3dac58380771227222493a460f82da04d409c807706062bcc14e41af860e464c186412d825a06ba143c099050e183a488c643047a244212fc25904be3562488c39f0046108a237c46f09910ce622a833909da139c5d8490f89da139c4ff490d95463094553433993ee11542758ba8834328d40d041038672040c110490b8b660faa484d00903c1241e0a6910f2526091a0eac1d5202924164cf89ae9207101403349018a2a231247fd2611aa508c622780d72119041e7178d7104ba3aea065c0cb0462041c6a848fd9a6a36a475d48fb8b6640ea15bc64d01b20ada47cd0cd062923de1f08d528f9f17243e748f582a620fa3ccc03500d91cae2d885ee8c1717e4303c6070c160b6a34ac6990eaa338a347c7d1082515d634a85750d1d148e3a187988a2f11cc224437787f2265417741b387b2148c28b41a183662c9c1bb8b70804f38340d0849f004d1b6e39586da8f572cd45aa8373149d0dd63d5837516c60ddc590449389263c523d5c37506f20dcc59d436386c60e6c3d548f3939e115c5a347e5a3ae26d2229c7e508a6281422b8bb688a7114c22c89ee836728d451f41ad836606b40f648f191b2327a351ce2b1c261a8c71144658eba11923f2ca0917a211545dc4609a2ba16544d444838fca13242ca842509051816302860906ae0b3246cc8d91fa6279422a8b7a91df2a6c5528457134923b6086925c91d7112c224912103aa078c57c48e78e5e1322351c6a31c611cce3bf873291cb1c4416a48e38d4a03d63bf80f491c3326489040818102107a46fc3ab103d0d961b288dda35e0bba11fc281047d236e890861e91b3278c5bc845717391e262c7878891af2e144ee8459170d19c6338924a91ab2e741638b4e91a7086408b909511a30a0c01647e18526180c09b46718942127476541e78ce2363471b81e71c5119c68b68d990ce23b3a1baca3114ae0dd451d44618fc211842528eec919f116422b8b36919b11cc22748cb9c5e45b476348c9954a269422c8aa2917b292c5208453149122ee11e84229173389c8b68ec0847f08fc18a4865a47e180c14947bd8b2a21922e8c4cb099214ac241418f8fa217440c7447f890a11fa2cfc2ff05390096165802484eb075413a45938902167a26bc0c909ad162e8a585928b0b12042c545738b0a15ca0d3c595034d0f4e24083d28aaf1be43de424f849e155a240d1eb001d10be27e84af0b0a10bc01185870901023e109808e916f1dcc83748b583f22992344c7730d1122ce1bb8f4e8bfb0ddc87f43dd8bfa0f721cfd20b073d0b7600382dc815b039405648a99bb23ad471291cb1d7d227e4e786ef169d225e8d18aa2833f2b440cf8a8891172d4c5aa868b169120164028e24886b3adc75d8eb91cda10d47494889971a23f2442c0970516461c129c02d030b061412941418282427a395c49b0e5518365c28b7308aa277200cc60d0f92006236dc6db15a521fe0fe902f0b1921ce01682870e5e0c52438d095050a47da436ce2b1c5a384c71784351c3d21ae6e98e888a0301dc00785008c6f18dc581833516c121a65b38b52842b026c10a472b89421caa433c4d110bf3dac42bc5350ee918f6454863d06b20e34868829d052a07443a29186865326dc54689a7057e29aa08cc67902310c6e194920b0635213e2898511095e1522423cd8104b6391a422c5d50a5d14c6905853086db144c257854a85db2acc53a8a8c84a7001c176836c80ef01dc0418fa6849f02c412782531869210e5c08b8909d62e122abc557016120c651f8335144d207e418881e908329ec5388333150920c6591837906e62a1a40fca1d141a283a3dec2e706d11e663b88d048eb315b43424673824619ca176c28505da0daa2fdc7bd20111436236850c8a030d643ac42038a02310426541c7838e1eaa03bc2030106484c2fd80070f3201da2fdc083242617ea3a8c7511aea39ec1288e328c4f157431346c58d3e14ba27fc54909fe1322313c54f0a461494527435d80e60534207816e8697189c3c0835d0696221216ac6c505a908c60838e251aaa095470a41198cee0462083c1070462096c12c8d5e8f7b1d543624557992a093461d45558aae15543de48158bbe0c523a8c7511aca09346ad48139c4e45f47604805a2da3ad23fcc41109951fce09c812900591f8e09e8cf08c33169493b86188d431a841ac447f88fe26ca3e4c18710ad140626584c9035a14042a247c585be47d228fc0b9172e2e1428f8a4889bf0fcc357415182a2137a3e1c64324d91ef67178e77049e3aea3ddc1711ad51ee650d8a0b0666283a28bc51714b90446084811109911ed62c1858f0d5d1e6609481688bf70bf492f41838c76060a21ac5fb012210d43cc8c048f630c64016810902d507ae1e681ea888b111458b47ad94f22a641998ac28f571e0439847a9807e36f23d3c5a71f651e1636c90a08eeb078c558476b83c60c8415a4767860605b23b1c04302d91d7e5868b0916262bf4514881f13851d66307831487df0fbc13744df88e2137a3a8c25b04aa3872397d22f0a8916a637e86f90bf102162d485ad010a398a395c6db1c210fbe2e483ee88eb04e423a472787e60fd426447138eba1d3c37247118ec2) (q (ReplayFast.packedGroup 6 0x1cfa16cc41d0a9d095e1a9802b881a00ac186416fa076032a015c40d02de00ac00783250c4a18b481d86d882df05bc015840d027a3de412b83c924e9095e0158325081a00ac12b416f82de1034015813d1ef20bb417183c90ce21524391871b05b20eac3dc42e3805604f41768f7902de103412b87bd0a9206bc151827d0cfd095e12b82d98f1206ba141c5db062907be0fc91de805705bc0158793081a1ef48cc830d060e043400787bd1842021c0f7826f0bca111c191837683df021c80085e5088e07ba015c16f081a021c800830d02724844043862d0c4a0c1c086800f04de176c2cc91f705c60b9c015829305063034144428384fe24c2015cc2d08d60e0416c8541005505be1c28325040e05bc3c883c482df0e143de800f081a081c043816f029205b41a19211035e11d47a582830a8e159a1d9c00f00f201641d9892f0059234e19b833513811f269128ba08c930d242064603974a115c5bf457391e62d4229ec015009a4952224d191146d0ffe1ff86490891139627684e9171d11fe4f48b5505962e92206c351003103563178c210f7a15cc06a8592803300641a6839b0649094e0ee87c90895006608b85b711ca011c1f5816502ba00642b59075175e18bc3a9860312260a4a00cc47f06160cf408b85b711ca011c1f5807902ca05741a6840d001e254400c82930b7e425421b84c711b207a429e8cd309c90066185800f051e180c469862f086e131c46c871b11c2094c00c844892a30d340dc48e592a20d3423f81170b6e0c94903840b070a424c270844f079223924a8c117069a23ea43ecf510e7221f2122c44d0fa20912239c3fb08e63d8a385cee30e163b7a472c8d911bf3b8c6b88e2f1cee16ac39648cd840e05a237ac207228517166ba80e31b39145e05d8f6288ff04f47bc8116883f02ec22744038472108a1c0c423049108d66bc8da11dc507a600787bd18ea145c46c411791be09b42d7840f06a20d2404182cd1fda481c08b83250b5e1c5c38f86ad072602ac472916d1869045e2d788df04da0d44166919b11be09b40ae83511fda100c2d792071f4a01fc041834902c60c2c23f89511c1e0c9446f826d06a23fb42e287890b5e481c11a82cd00fe01e4041840f022e0e1446c4117a242233428b81dd03d2034c1fd841f0dea045c1c049518792070c476858a8337315c0cd8c08929f0fec227494d928e45f491a8e309253061c28948eb84fe24ca129c64d000e1d5c324825289cb0fec272844a84a70a4c129844b11d606141fd48e5801e0ebc3ad88e512511bd68d086f52255252e0078cd309c90e061c087c91ed1251e6de8943a2fa3772258c4b122e925061d5820b103d15c62b891bf0f4124fe71b8e7f04a235e22b1c56321b924f612a824d1ab114d68bf88ea89c314d415a4061875e0fd4030876b09c1094e003917f0146094a49dd1c51739019e033802c91bf0d341a888de926f2f5c8bf493588b2115459c493381a20aba498c239005924be04f8292925b384c8be8e7088f711ec4d9492b9dbe36e40708d86816f02dc05e861a8dff081c37f4929937e26e42748aee8a6b14d4849406180c20ad232fcad513d1135e32f8f6489233b2476784911d95095e26b8256924f00d401f8d4281e30a3c0784925816e02f40164133816e02f4099412d844a02c4096413383fa04cc30d42458896112406b8244923f38dc0668ece91f30344159487d8fa209042e6805f08a118de31a887c87f7034c1fd402b8e9e00aa270c63709c1237e7ff841290630eac1ba80ab07c230f23dcc3931fd91a0e5bb8b9908ae278220eca110a522aa2151c41d05450b560a684e10e9a0b5233fcbeb0d0619fa151c2a31e76122479f467f86d20d9c33f91d08a3b297c28e8a5a85ab1d543ae82d481d70e9c075454797d6151a1eec3dd026d18de3aa875d0ec20b522fdd1211ea20ada16fc2df0f8a1d541b445d3969e499c52445bd8266406a0d6c1ad0a91162646f85bc837b17ec3c38077001e174c0de86610c4614bc2c486e5233e0fca289c56d0a2506f60de85fa89f713ec3dc42ed8c6e0bb227dc831066e0cc4516437d8c4e13ec5d041ef86fa07bc47c4917922e247a491cafb213d0b763c082dd0cc9247e1cc891e80cf0c640334917826a237a36cc6d9212117ee13780cb02da04f448b86230cc616bc3308077001e47942ea852f001e467c1fa85fb03c1248605580cd1869247e09a85bc91bf02f405b831920351c5638a88de892f026c24b48f986fa23e248ec077111106f62f481bc923706dc84f49198bea2f6246fc4551471137e46f84de8a33149c28c49178bd606f248ac0530db9244e1fb80be921f3f5428041bda3ca06f2485ca4316920dcc59547c787e6130a3b7c99313d106f60b68139027a242c0de460f834213e46be8eb301ce3c3227ccf4d121e27ec2748a02816b039c05a41bd8bbe06f2202c643117506f60de81d50fde473c347836380ee003c11f906c837b179c0de4359850a48aa143c287017d06f60b68139027a242c0de41a186ea28cc27681a083df0a1418a41bd8c1e05b409a813d025204e40ea8f6b02362c1c03b800f03de1d743ab864109f2424406581e10bbe104c804840506b200b423c9269103e244c3dc8a770f5a149c540876f234606f20f7c60f02da04d409e81290272046c5838077001e032c0f083631f96) (ReplayFast.packedGroup 6 0xa3400783250c4617543318661062a158c0b981a70d3e07820d3c1e1027a069c1ea4173801e158c18a8b07049e0e741fa83f30f0a134443d8555001e0e6418483d50252152427c894f0546475c19c8445113d011e0238fa102e5011e0db81730bce00ac00688c90b5e4924148828d071a011c0e487cf15ba41320e4c2b1079238bc6b88d9b1cee00e410e8f9f115906de0b985e70b5e00ac065810718ea091446c4107820e097c423417380560034146800f0b5e0c9431185d50cc206f418a81730d861f3a0b9c1730f9e0acc0f191f282e7485c41f404791fa2692015c00d07320034015817305fe011a0b9c00d05fe003c2ea852f0cc2198c31185af001a00ac148828d0c220bf42f391e5065e0dc4007838d07060cf417887cf10f605cc2a481c90822103c2b1822d07ea02ac0f086db22fa06dc2a78e32845b15244d9854f06523ddc4a68eca83931524007870f200a0fd416a81e10ea2188437b850e82e747940b98411016e3f720b9c5e70baa47940078d2d0e1e424c39383f50816131c7d7851503a21ac44448437112e013c44f8b6b076e20a4416882711561edc44686d50392475c061822d03ee038c0b9422d9ace35746a38227057907264cb89e919b227220dbc0b1075e0ca4126918c805718ac0154137805a026e03c861a808f10341d483dc80570e54394840c801b003c015809b026e026c015800f0b6a189438b871f001a06dc3158046836f167429981c8808f0ebc3dc400d801e00ac04d8137001a011c2b3809b078618ac1e4800d00561c7c38b800f0d3a16641c9824f1241011e01586ad013500361a8809b005618ac08b90630b6a0bd4356869d21ee0fac00980472342401400641378c4a1a74223412f8046061414440f5919e2d0206ac69b0bf1026e07a809b0056465c2f680f5005616d404d87bd18420f440db81370526012431782fb1e8a465c5ea85ff249204bc007831b01aa0f2409a822d00b2093c40f8c96845b467c16d41b7a1ee0a4a09bc0f5013600ac8cb85b50c5e17fc3de8c2107a2492414980a702460b6a07ad21101e904be04d8117005604bc87b8864825f0d3407ac09b00561aa4192409b8056026c07a85eb0bce198c33084c30f8e075c116856f049e078207ac02b001e1754362409b8bd600ac180802b0b6a003c37085d50cc6198429783f30cee19d434f83af03be075c8f2809b06a622bc0538672813702c40ef83a90a92143c3108cd718ae329c12684de80c31ed48ba8512805703d4030862b0055018609b85eb00c204dc07a91e500fe01e40978307061a043410d813d01361d8412791671211026e03f805901360eca097c06100f201fc007816502c60574185812f06fe0b944688292825f01840b1830b02ca0cf403c807f026e19ac8f2800f212a175420886610a5e0ba40168423205e04ba0b0c9df09d6278a074c1f720fe03a2097c9b309920ca42a783750a923b1205bc8e70a91018609b91e5026e17ac0308307026e003c05b830d060e043431485d50cc619841914061826e003c030812f051e155c422415b82c201240ad8135122504be030813701ea003c09782f3027a04d423385490a3e06dc58a412f861602de173884480c304dc314866b069a0cf403080b702c2012409e815b026a0fac2a489130416250466b841d106102de007830b0e1e04bc0fe80b6825f334c17786810cfa0b5a030c33d069a04dc33586230c5203d4007812f027a04d47bc85d50cc6198429784131ea201840d08889117104be09b866b0c4618a407a800f061640143879093212a1a9c1cb82d507d2152427c81a1025d0fa609b862906164254149800f098e13242a283e91ea23ebc2ea861f0a250fa614989371ed6213c8d0874b0eae008c1fc43978616425428a84c70a3e153c28789b30d0214f41f541b190de06c2191c307037a31e419183f8825f04bc76241d18a8a1cbc3ac41b792560e5c2e2412f825e360a09bc0f5005504c677284951dd904be0708dae81eb003c07a85e7025e1894316877f036e101a097c5d70bda16bc3de813707a20fa4206812f227a049435f81d1219a06ba097c5ed07d216bc2eb87bd07a231d492480f5025e104420581e902610fa61d483dd078104c607a83e90bda10341868485096e12f423983c9026223e2239cebb1d863b8c6b88e2f1dba1c2c282412f8526045c1e0830d090a0124239812f19a511ce00788f908e60f2446c8e0e81eb179c07a81b797aa103207ac00f036e189431680f4836f0c340db89ad0e26003c2f385ed07820c1c0868591009243dc14788f9079219c470781cb078a20dc10d45918bce1f8218dc6bf02a60c6c01188f8836f179c7d0830d0a9230843de81b70b5e0f4414945678b6e3de41f5807f02d9101e2eb840680e31e9400580708a8f30b44a543658b221f2204fc09f06c915063c1924e81af035c87743598dfa0d6210dc21b0c010f4610c86c080430f44010451d8432221227fc6f309fd0db62b6836c86ff086c2df432384360c8a064c0c906fd11d65828a768367294c0d9851c83972eb40e586de888f16bc14144018e9e23e21e2c401129d072e22c81ca872f039c0728d3c870327f44e7402b80560e042068347072e0c921c0cadb00550dde068835f86be0aca161c2c3138d0d4e8178c5885c701fc12bc0790059026e04d82928057095c192802b0c92))) (q (ReplayFast.packedGroup 6 0x17ec537889d169613ac0c08b4e881b01dc4e787f7070a2d3a1a7c40d06fe01dc18387ab06e20d3a206c3070f561ab415282dd06e60204599840d0f062dd2206c2a505ba0dcc0408b33060e1eac356890b09da41d45a742dd860e1eac1b8840d16660f441b883070f5610345998351000e0b72206cb1d00ee27240e3927305961dec18387ab06e20064214840d14421ad4199814f105222ac36a8687070a1cdc48085d28853071c939807713920c1c3d58459070a174a206cb1d081a0cdc9388343242210c42e9440d963a01dc4e481c724e60c1c3d58c1d16520e145b285d309d62cb20e3c371060e1eac31581c71666479421485d30d5a10c21a7c30d1246490216ec62d0c4a238a152c2a500ee265a152c3070f560dc4152862b05b9071e00386a5038d0a9651b9273060e1eac1b8840d054a0d3c524440d81ba00641e8434f860e0e143d542a596660a94276921112150a965998077132e0b2c22c83070f560dc49388337054a13ac4628a41148a145400c90d921f5020618387ab06e2001c35284450d3240b4399862d0c4a14cc671833f069e103404083af033e02c2222c3070f560dc400384c4886313b44854307900248e451b42ab809e227c19b889684cf16cc678406f84b63e8a01cc5ab006609741104037867a099a014c02908623c02014c0291d0a0aac6bd80531c82094401980371e0a00e477f85b3060e01bc3d087a30f2e1f5c602868d1e063c1c25b8f7920ca3c2c8f78da4860f0aac6bd83071e0910c60148e85055635ec0298e4104a23c142058eff0b5a46f4183c0e71d610aae222803980523a147208945107a1f7c0ce8eb0806f37bc01b80391af610442518efe807300dc2428def00723c0c2328eff0b660fac0098015093e123478486091e0d00e60148e851c82094418380291d0a014c72082511bde3c142058f01180a177442440379d6200a47428e41049a00dc1f08efe806f102c7208f0500523a1478080571d6209341f08eff082235ec0739230805f169c01b819c80533ac472080291b4a00e41558d7b04b600bc3ee821c805f3ac40148da5055635ec0708e4104b61e94218802f1e0110c6218840b1dfd10c675880291b4a0aac6bd8e4104b616b442587dd107646ca017c055005d0aae15584111dfe033472042ab84d63ac420785c914c6076414f84111dfe01740148da5042e390466182591dea10740b28f0b24f220cc42691771d4a0aac0f68f0100fe3c148908187053210c478140299d62390401484671af610440418eff00823c1423782591dea058c20e8def1e16128c32a8bd90bea0a2c752446f9c82330c1f084a300b237ba233c0291d62119c78080551c82096c1488f0b0b4e3e8c0738f0488cf3904758825b08160c1e0668efe80530c2c66180291af6020c02c4029860e3c2c758802908ca3bfa014ce4104b600cc0148f0508163c1c0738f01099a01547d1857100dd0c1e77c8eb11c82169c1838eff082216cc8338f051af63c2432a803304b61c347cd430788ca35ec0b1830688cb3ac40d48e4088bb01541ca44478f5e3e52222c4111dfd10de7b98004883b020c00c440789663d021fac6f121650fa61c08b4e824f049c8da43dd80320a72006c00d0d290f5639087190d4a0e4c2f743d1800e131434c43c3817a0faa1d9c7770da904c68ea847a81b7124406d8130873b0e741d940a380ee028a173c2e71f810ede112910880fb01f406843b387fa1174871844e873b0ff43a784d684f717d413d43978582226c15041c9872e28645608ab508da07221cbc3970a4e146c55c846d15790e5e50a8a1d08da14621cac03322810dfe03b801886a7288c4cb82bf146d097e2f9825e86732d245c382c115c10c9625783ea864713642e7867b0d950c6e3a787570e610b9e49e8d6285cb051c5af42db8e821b5216bc7830e610b561638a36857b001c23385790a250ac644e887c851f2c2c5c48333169102160428e52851b12a4249425f8b4618747c28f7c848b1e6401a91a8822f045c14b420388ca47d20e5c739113a0ada0e4c5210a4e2aea0dbc2850529069e0ec868e8147028c17982fd003206da051c4c90baa177c0e4833d10e20c2c1cc828b067a47940e4800f0032177c0d385d501da0a9c26484cb053a0e0c0e5807900fe028c53088728397479413880190bd6179c15384852126104c7a88f6b22fe080c42d8889121a1d7c46f892d044e1f92051d0290146072a0e4c019052e0a54053839902460724116c16502ba010c48941c98032003c0768297052a0e640e441718f7605c46ab824d1ac107a67318e3f14b2372a0e4c1c90825072e23b802c8393177c2ea82a70992334c61681c908de11b41fe890e8393132c20485cb1eda20dc241878d0baa177c05bc0b70a8a13fc28041b7853a2bec0a0830a834f337431e40c7818e23044ed417391ee35aa06dc4a7091e3ba2049c54b0c421d42032c09301b50066006839b003100ae008801d0789006601585ed0032019401592110acd0296229868b0395019600c817300560034007808702da40040ea826f082616bc0328291051a04a409c802d18ea029200cc173001a0e3417f801882e717ac015404782ea4762015c00d073600ac0238411081e05cc2f385d71f422f542d787bd03d2232c1e488570b2505ce0b991e5064905ce023840f001a01fc20885af0056) (q (ReplayFast.packedGroup 6 0x2bc5a4888b023647620cec143025e120404389168287050c03b83bf0371066613e829482870dfc0a1878f0339050e0a181d682f30dfc7ce4143833204bc32181790e9a050c55181df09d62a7c11890dc83bf04bc321823d0e9a120419e81e503be004c0b0c7f302d9050e0a1833d02f2082c162807703321d340978643046243740b0420b80ee0664644874d025e190c0bc820b046243745ab4231881e3d44270420b867a050a0f2c911025d077e0978643047a01fc0eb84050e9a008c1cf41d780ee00640ce414380ee06640bc814303be075c207910f02c1075e0ef814300ee06640bc86cd025e058458a82e103ad077e0ef814300ee06640bc812f02c200640ce81d50e9a3dac7a890dc83bf050c03b819902f2103c0b090dd00321d340ce414380ee06640bc86cd058a077c00c819d0e9a0794207814283cb01dc00c819d0e9a06640bc86cd025e21a486e81d51ea23daa0efc2c500ee066464481790d9a04bc2768c9110d2443c170840f03af101409d816c82ef149c0bb419d9f3a04ba0ccc077025e1e3400c8f9c82f306642f3819900ee05e20cdcb55174a0b1c5544199954e01dc4f382c9058a2e8c6308b5283030b54525417997aa06e2097c3bf025e01dc4e94143a1ba21a2097c5eb1239048e320830681e3066421b81fe816301dc007887e815b128425180b4811719048908230806f00dc6f98df906fe37f40568df70be637042088d490116376a056c0b1006e37cc05685b306fe37f46e085a700ee102c2779065082237d46a48055072a37c41909114816337446ed8df906fe37f46e085a7016205e46a440b1806e10446f940ad806e37cc6c580ad08223522056cdc106fe37f4056927d1bb502b63ee87af06fe37f46fc8dc11f2a00242d383a31b82096c6ed405d8b4a1fb4401403781e2352401b840f1be900de1f680f11a92048c0ec829f06fe37f46fc91211bb600dc6c580ad053210a201bc12301e2352413585c909a2076402e8043016204bc3e19131006e1dd40d18362825f03c46a48ddb024609ac268807720760d141e081b8816316c40588dc0824737446ed8dc1008206743ee883b06fe3f9c6fe40f3800e0c5414486f9025d03c66e081a91bb502c61ed8bdb22f902ae1d3863680eb09f41b381dd030101c657d9219053901862d58070805f01841a680ab016201dc03a83af07520f2401781d70816179c0a140b1805e07940eb841118e501d603a8817005d02ae0178411041501d661a824f00ea325412b8bf5005e02c405586e1195616ac2088bdf193e014c1d140ab80ea325405580f104da2f7a078c25717ea01d464a80b100a60c0465585ab0746327a055c02f009a01d464a81e50ec2102c27182fd060204f409a831703c101d61978061805e10448cf403b81e20f72017c03b01e600bc1ee403b814e119a017c311075a0dfc09180a701e60ebc1d489d3075e048c05380f30752222432883af0756048c053829722fe03cc00780ab0076077c12585e10bd20e6c03a819b090a00bc0308aca83370f846248c5a805f02c42ec8465005e307c2568d0e80eb048c05580b1075e0ea403a8353033606742d683e10fb21214443802722ea10bc23285291f1e342a217c0b1033a3e6423243ad862230440558c35085e45f2188c2fd06060bdc0588753075a1d842378c5f186e30ec18886e50da62c42237c24f019a02aa233c2570245119669491cb184d112e2e488f4888b0fec22540f5926a03d2218c1f3159110be25180aa885337dc30f8dd4881310246e380311ab10c7618e87fa881b3f3c407902287d71dcc32e42db8e760b6a123c58f239e091a00ac42f095e0fac00980150c1101c601e856122be01c43ee43f184ba457a1e2c03310b90dbe2458b6e86bf3e8c0058580842f1f7c50f41478fba00f4562401f803e0f12093c25706dd044e0a38126813f044c04f41fb848e163c10b858306be09020f7c1fb00ee07ba010c3f1004105be125816e878b00441e2437789020dda11fc219047d091625185a51e7a0912149cd8f019a369a078c29d01e20a4a141c5e5050503c604180f0881300cc01e8d4c87eb0fd43bd877117490fd65a8876d16a902d61fa8d4f1b9a379405a81a91c0d02d62058e0907ea353c6e680551c1602d46f2406f80aa01ba1cac25d07290fd66e6841122da381a1d1c0e31f450d6e009809912510d3e32383f4864f41ac0438fcb0811016612b8058849f082c0b1824e84af01dc09a82570ea641d218bc75b07561d4c1d48c97103e1cc42a0905284af0c5c1d783a904ae0f243b2909f106e23c212bc34d04ad0c5e3b28753060f0dfc33242578162089418b413380ee003c099416b86a205aa0e0c4a30936378208ac1fd00ee003c353811505c640120dfc1fd00ee003c0df81c1200a02540be804304ad05ae0b6807703fa05ac007807f06320b761cc902e830b0e240c241cf888205240fe8077001e04cc89241c785ee0c9a0d2cfc5116d060687088be82870ea438883c90ade0782040c371060e1eac15282dd074605d41b98081166601dc4e781f106fe0d3c197834d067a288435a840d168e154c06281c724e606e42b987730c6622dc7af889906b61bb442a81cf034a2d3482a8143169606041f6866f16e910360e382a505ba0dcc18387ab01022ccc1a7834d24e20cf45109273081a2b441bf8371089a) (ReplayFast.packedGroup 6 0x18cc05c855d146e01cc52283a100ee265c3bc807d0c2e047c5278a2f05521bac416882510aa08dc2699054820b2f5452640dd876e288a061c5e7149902e65268fa1149102ae3b983b100ee01ec4cb8019148a1acc05c8a491fd6428c43b80810156494c51140b980fa01dc4cb81f7076201ec52286b300320e843b982070172193c4128827046e223431886350c66288c52080d91ec6030c94a8105148604f4908852b070e0d8a061d253010102e619b833314220d0c514407b946e02e403d8a29081e443a05cc0b9149a179c1d340b9946e01dc4cb807d029a053c52480b9065e0cdc1998a1114524704364880d16ca1f141128a2314820a94061818281731ddc3668077132e07dc03e83bd105a215405c83ed07fa03745209055149502e603e877700ee265c0fb83bd105622544168877105222ac0a78a49029a43742768a430cde02e45258feb08b2145431086b10cb21b5430882de817304f405c407b80ee265c007814d00d201fc0438a11066201ec520839d0c8a43ec1fe8a49149a1d742768a4302a2253a0b4cc6100f2021c0b4840f120d05a652581cb149a021c508807d00d20d045148169066a288c20682270fce098a0b4c205030e292c0e58077132e01f403486e302d20f1c52441cb840a0d541ae418780ee265c03c807f001e030406282311482061c1fe81ca82d329341028087142201dc4cb807900fe01a40078515041a29240fc8c611496337c52083fd16ca241c51487f71446036439c82b70462061c44e40b9a3ca29240a688e900fa05b40b49093200a0cbc1028a370696231428a82d51486189c05c849d093e13b43798f6908f202d452686a105910b5651b832f05aa1d742f380dd21b90d2e03b8997029a11548428a4085ab4794824814d11d2145486482d50c41037603e8a4d0eee01dc4cb81f7077a20b442a8877029e29241f683fd1482031406e807b087e10ec45a806909da18c420a8515148604f4802834b0a1a18821a5c06902da412447482d585aa1ab43c080a307ce17da0a7d1e5029e46ac1a58337010e28421a5c14f235601a403b899700f60e74520414f873a01dc4cb8a4b065e053c415889500fa29041a588b6874f292c7d08073829a01dc4cb807307da29241d3864514810e9e03e80c5118501ee0fb807d018a03742cd8f8100f61cf43d98a4d10a6436c03940dd886603741a584550573479452440cf819e0ae44d543a3908613945c984e7173d04360868422822304442e8439f8382127c6ee42bb85762092077c15f01dd0e4e3ed857d0f350d9e01985c2863b081c29f42578a8e24dc1b3425584b609546dd419983320f220bfc01d04ad04c609a817e815704c405540eb826203aa15dc1310f390a4e0988748846f04c43e9422384461ea47144223808200f46ee42018b6208dc18a405980ee01620fac0771235070e41e87df044504ce5c5846d172904c603e81f4819f033c54982bb15ad038618e88c0816323f403e8ebd1ad2389426785a708163e8c02a8eb680df133c14980b101c201bc7218e451c920154911406f819a3c4478785a700dd02c66bf80cd1aa9026e1cc80b08037004400d809a822b07f403b800f205e186a058d1e503fa01dc007813502660b740b58ff3037e0804034808700fe0c6408a8539035602c405380c1065e0e4c207908b02621da40e180e916910e4e09a813300ee06fc29c8087040247940b5840f13ba04c683e84110f12422c261874d0261047601e811d1f1506ee03b800f01a209fc0dd417f8d4e05fc08a4367a30a0a5a1b1c89d0bf506ee18c81ec829304d4099c441029240140fe8399026606ea1abc07703850b7e343903481930e6c8e782df01921f121a9c777106a10c20bac17506c10d2e4cb8a4108ae292a017c02f0c710276017809c868b00bc24b432d805e0f5218dc02f080d056e017815a862f00bc1f74313805e244a0d6c02f035906ae01781aa862300bc3034111805e0442170c02f0c090b56017834a859300bc3684299805e0cb210ac02f04290a26017845e84af00bc1fc424f805e0fda11bc02f07e508c60178860845b00bc1c94219805e0d5a084c02f021107b601781ec83e73c947918f2b1c9a15647624003805e0ab400141df83be025c03b909f03e5082e01782190c1507ce0ef876303cb01dc92341df812e086405e81350b1906ce0d98bc507b22efc2938bbc83af192c5394143805e08b2059c013016501f60a1834d00f906e60f881f3033b01dc4e7412f825a48f207bc16d03aa41b413f87f280fb050c2f5807c81df00bc24b87b08167008c475407d828602bc097814300ee0efc0ce80b3166201f45878b51023604a409c8135027a03bc5258b870c6219345bd855303720fd407b847e837304bc1cd8585037102ce097814300ee0efc0ce807d0166273c4e489c30ef6075c08d8129027204d409e80ef0102265c4ee86310c9a07cc4ed855303be03dc4f4839b037103de0f983a10dd6481429480f7208e0c4c3e541df82ea04bc343858508fe1bac8ec41d7815e050a0cec0770032494a059c3bf059602cc5a985ed028502ce097814300ee06741cd80b3061a04a409c80ef0373006418d40ef8806162a059c12f02861a74355885707a501f605982370eba09bc15a80ef00f906761df82cb163a2d5437587730d9a050c0ce8081146e07c40ba8b552422)))) (q (q (ReplayFast.packedGroup 6 0x20520c1c28506d105f61fd802d03063d8a015c083001e00ac0be8516830f01f46b440f183ee0b2c0784183814207b208ecf5111761f42083c0f703b103f624285b908c103c63b883bb08d1037e3e885cd089d02a626e84f508e2253a046c07d000901561a2829a80731d741918450800f05b4003843900861632002c08d1bbe232c2088d71006200147178107228e1f743d291891ec1001646580051dc602346ef84111c5e35c4204820f08163b441e6805505ea0dfc7558ee101fe169c7c5811d1f7e1f543ee87950f8202a48b58d9b093e0dec76f4005811a377c71784a5000a3b1c0ca821710790016208808d1bbe03c475d86d31c5e16ac01e84a50d0e32746b8810706be00e41f881030fba1f6c07e80fb03ee024c3e088811b3600142ba80df05764312078c1831d560bc4761808d1bbe38bc2528687012603c46cd41839c5e02346ef80ff03061efc3ed8a1e830702346ef8e2f094a45aa046c08d1dba060c244848703863b1a0c1c08d1dba38bc0c38ebb03063b8c33485ab0da60f143488d71114a104441d81951d8d060e71781871d76023476e82fb1d56064c76381831da20b4c2078d708327064c76f81871d7638bc646840b08223b847688d710b4e06c20e1d1531dbd061e0c38e2f06023b8c0468edd0cd2058c6b881c3118e0dfc77041c39c5e16ac019917b114d064e707837f009a064c2608ee2832738bc77085a7011a3b743838193114a0dba0c9c08d1dba38bc7708707082235c42828ebb10c6102c7688aad05e63aaa046ce2f03260dfc77085a7011a3b7c0e1849b1d8e102c2088ed11ae2041c22e41c39c5e064c75d837f1dc2169c8be8ec7081610447688d71036301541ca419386fe023471783011dc6068c0b18d7100663b7c770849d03263b1a0d1c4b704cd02361bf808d22a638bc7638041155e3b847718193838606520c3c2fd1d850236717837f20c63b1c4508ed51dc217cc25c84f3128a20cc4048421011202340fa8d9a83072ab482e819482fb02741c8417980ee003c05d885a823307bc1eb8a3c81a307740688119249905065319050827f0374846412780fa2012031c65505a1006619085c914c609ac03b8063025a00640ef87670529018e03b801906421724531826b02da1724531826b00ee0c8409683210b92298c0ed81d304d6052c18b806303c6049c193824b00fa35a47128eb70f4e1172096c24b003202c208ac041124d00fe01f803d15fd03ce252854281af04b409f82b4819f142c89484ee8173241446980b8812701dc0498c67027a10440258115012b012c05f801915e9024e049921118cd024e2d98f4307320a2c02585b319a630b404a813d012502567a0908d117610141bb91ed240d024e1cc838d05160e6c148837101ae104404982f102d9024e669804b126602fc04a84ef001e104420585b306120cbc07981d302820f242f385d50af60db427188cd0c42151406780930ea206c20a0c5b3001e104446f82070126151446c85d506d903ce669804b126602fc04a8c2d09de003c20880a70b6603cc28a832502820f2446f88d90a563d943b4857300e614ec34141418baa0d6c28440f3801e104420585b30ad2024c46f82e70792033c2f385d5054e152c280862123ce06c2049c00f082216cc46c88970baa024a06bc0d700ee003c205804b073213bc669844481af01dc2d9840b003210440798afb052a05a414280d702820ffc65885ee828341942778141039d035e2058169001e448402585b30b52175c2fc851d237613bc06b40f38bb6003c2059121009616cc00c8afb052a05a40db828301e646ec277844482d3448429a4151868a23e20a7cecd1bba3aa4714810da4ca366207bc40f0c8603743b5837f0af6138c0b2856f01ee10442f3818b020b028c1d140f781ba190c2a681630ed60dfc03b800f01ee108c2ef85d5052a0a74140831505d20c2c08c817d028503de021829c81bb05e43a6864310be1724086823d2142037407b877520da09fc140807f0209047e71b917d1d9d04362f581790e9a1e3c086885f0b92298c3c0878d0bce190c23a88670f9e3d4486581ef02da09c413e90dd09f6046c09e82ed09da139c2928b3f0bfa2f2a086c1790f021e3c3c6874d0bd6179c3218077021a219c0ea816d20023dac836909d06363d440fe90dd023e04f4307411f851623f409e84f8821b05e43a6837f0c8608f485090910b92037420880f70eea41b413f8281020a010c14e82f900fa22a2082c643047a01dc00781a3102903de022810c81bb190c11e8077001e03da061c3790afd02e64d789d906622712005d15f0fba002c2a840b3816610b2055c07d1bb101ee12a8d43049a3512004c0e30b4e46c47d187dd0012111a039c0ab00f6291403984eb057102ae03d8a4500e6292c27584e91492290c2b58a4f0dc628dc94a85150a5602ac3748a4680f701ec0b4820506923f2a039ca4d0186292c05c855d00e6291406e921109ce290a06ec0b90186292c2ae8a4d00fa28440828a3700e629140a7811f14521adc1988879105220944088fcf226e073406e411f949a030c52580b90aba041451b8073148a01dc4cb814b023e0a9485184e70a2a290c0ab86a9027a1fe20a7c105146e284403b8a4102a2053c51441518186292c52086330172265c22c81f900fa0cc40c9414f8296293435f80c31496) (q (ReplayFast.packedGroup 6 0x44e03b800f03fa083c089813680e30c040df827d0b621b84013807705fe0d3404a8124804f0c040d081bf03160c0417a82ff00ee1b841bf91e5030628ac041807115f6009c1539005244d060e03b800f0d3e064c2f8848523ca17540d0818b06020bd417f8c610ca20dfc0c181ab0c4206cc25a8081006e3c9c7958e4d007a2b142d391708367020479586191e2d06ae34f81a106020bfc03b800f06fe16c42b6808300e240a480285108343062c18082f505fe01dc370837f0b6212c40d085d523ca15242a2869f010601c457d80272052401415e41a1831616c437084b106020bd417f811303fa01dc0078131003624920c5c077001e1e042968306825b0ecc1678ac8824b033c3c5411f925a23fc08f82510d45047e11186a301b30f847668ddd001635aa064c37f247902de3198fc7087900fe01f8dc281070dfc14a405b8d7e20fa02cc05900b6020c049839907360a4414580cf0a8e17542ef91e5016d016e0418093071a0a4414580c9019e194402c8fdd0db60ca4042881b0446251c08f805b1f16472c3ec8ecb05d63b32064c0f7019d016e71a8e1f123238a2006c00d069a053a006c14f001a016c06482090315032600690ad029d00360a7800d0bd62e1a006c00d024a2e1403b89dd003301f40d0400d829e0034570807713ba021c5a4824b129201f42f58b87183a2dcc83591090c9a036413f823900323d8c2de84cf09de04b2006c37f00fa003475e807d1692003403b89dd03ee053c2f58b870c9e20ac44a882f0c6a1dec1d0865d11ae41d47d0809b06861e0c5c4807316162e2c35a80df06a500360a78b49001a032441588950bd62d240928b850efa01dc03e8b8711ae18d432e4125829e0d0c1038125051d032603b89dd03ee01f483d9081170a47945c3400d829e021c03b8b4912920dc4115807301020de45c5800d01920a3a0b5c32f03c5053e0b5814e8317235c046416b9f42053c5ea8b49170a06ac5c5816b0f0e062c046416b80ee27745c3929702d601ca0d5c14f02a301dc1a8800c829f01f40028151029e47940c5c077024618320a8c08d031641d40a7c08d02a2062c3c8814e831701dc46b41518f1a01dc046860d0e9a05420a7c74d169206ac03b89dd170e30745b9814f17161e0c0a8d0fb0745053e5c38b49035601dc4ee8c1d16e61d345c4877700fa07dc1de882b112a20a4455882f07421c043c9809b00e60de400292950a2a43ec5c086b30daa037c291865681bf194c381829280bf2384120805f01bd049e0e0839f1d95045e46c808c800f04d4003400b8b4e002c08540cf810e06cc08b812700861b8c2078083013641d40a1921919a6151c3a78097097e0f240678434824f010c04185c904d6026c1038a630625033e3718fa1019e075a08bc1b30dc6103c1bf8083082201a4043809b00fe081c83a8fa10ed20b3408b812702c62084197800f0632448403e8073000a06e44778573077a20a43f48265053a141c0c58e7322fa053a093c07f0366081c03c8083001e045c172802c822f06cc04390750e9e1d347d0820700fe1b8c2088117004617240ec8a6302a1045e0eb8127042a045a0d9c083011a021c46481b3039e07cc19a83311fe22f541f441f3811a020c04388c90366073c46c840f224207cc113807d001e01a413187e7101e44dc100820d196a053413a9084841b2e444ef8459171d08061a88083011a01fc04388c90366073c46c840f224207cc03c800f059a3fc4129802f07f610345ce893b09da32d423888d683e72b9c5748459136906ce0468083010e01fc46c840f224207644bd82cd067a44840ec897b0296443c041800f08221b6481e832b074616c4476894e83572a7419b8b8883530dfc92041a188b2001202ac41d00f2057c0ac87f3049e01520adc3830c7d034635c8684819f1d3483a40bd9e922b3415f89cc80eb0bf40ad829c804f0dfc03b800f052a0a040c98677053a03b432180f70b621dac2f583010d3e02f401383c30d2e1d1c7b58fb7089a087c209402781da179c321876b05ea01dc00785d504021e3c14e8295060202f414081930d3e19dc3a5807501a206840d980cf004e0dd440941a183423b12068c0ed0bce190c3b582f500ee003c2ea82010f1e0a7414a8301017a0a040c9869f0cee1d2c07b80750bd603440d581a11b0639340d4825b1e2e13bc0f941ab81da189a068ca33006e034416c81b3041a033c14640d19c9a3c946c180e704b626aa05ec077001e0a040c9869f0a9202f406881aa84032f9410040ed80ee003c076427d86fe167a12ace5f22da3cd211ed00103aa0c72115c1350b11001e0fe8006842f156c44e41bf873206fa107c07f0291006e03b800f003506d614a81b5052d083603b8b5c819303243e2416b826a05aa045c5eb011505560aa89028287020c0a141838dfa060a020c04106cd007e312834e803b007400f41d18b1e07420e4c1c905b1080e1158202801b0e6c00641fb84aa3f320fcc07702b507d63a5830683db41ac158910881931b1c06441e383fa0e6409a800785ba001a010c4630041031e03e80c683bb16cc20887e302d9076e2d9841103b633c40b641db8822055a0e9c37d0a9d073e4e18b0d08b22c3a0e6c0830a8d072e25180aa827f0a7c8464017827e06f2008c017002600443f941c3934229ec1658a82836307ec15741938baa) (ReplayFast.packedGroup 6 0x74846808b1e82063c123823e80bb19041398023002e103c7d78775004e028c2f591e500ba152436d814e80bb005c2078faf0eea01fc32082b91962041c1bf805d026205fc14b405d881e3ebc06985df0baa0dfc01886970a06061412b40238822005c849840b1f5d005e32080170046102c15b402384ce005e091878d0f02190400e8017026a152403881c0802f048c3c687810f1e005c09c81350e96190400e8073011e0174011808105f606241b5405d8c820074091878d0f0204d4039808f0f1e005c3a690fb00ba008a047c13503a60d94038c227084e05e202ec135010204f40c6800d08fa0a8a011c07d1d89005e0088641003a0b24069885b0c82007409185eb002e0b24011840105721f4417e809d0379005e320801d02461e042f5813505fa1e3400b81590056057c20783451962043c2a4807080a704240be4051849e4232025ca3305321c5440f404183ee07ca01fc115008200fa018c39900fa00c412582fd06fe009c1368269037e021401e80271b7a38a471b8d531c2624547be403d9ce60f8401e403180fa00c201ecd6b0e5a39c2018c027012600c401e837f004e1e9c17e822304421f7441d8143009639cc0ca8d6b004e0dfc3d3822304421f7441d8e73032a002c766404b86fe351c6f188b11bb900f6018803d02860bf4145824f1b7a009c71b804b1c52014470986fb14b2388a028ce291aa6014c0138e370dba3df2025c0270482093c13582cf081606cc025886c806302a401882ff1c6d00c61bf80a91c6a168c34381431aa60bf46de80310516387c2fa803d049e0344709805d0112026471680511c6202cc0808669081607ac7154051879e354c70980531b7a00c42fa8213014e06cc71480c700a101760a180a91aa6093c01e828b1c3e0bf46de80d11c26014c343803106fe38d42fa82130482029c1678e29018e0f2c05980fd1c5a0244028cbe107ca01cc419880900a23d9c12281f1011e017422b80ea81fb2f742ca82e1014626a2059ce2907961a1c6a980c71c260dfc71a85a30bea084c718866901fa1fd43e68229100638b405984c915c103f67148d531076062a068c37f1c6a17d428a832f044a423437d8f4104c20a7c711830f0fd646e4411880b100e218c3f8880304f209dc7169097011210ac24c84fd1c6102a601e814305fa0a2c120824f004e02a416780ff01a2351c07e81fa81ff24fc07ec1b30095034650f81b30096051c73c82511ae5012e2d9804b211a1bec7a09131080a0ddc3ab80d111f502a612782fd0286009c05440c783f605c4256893e815339cc4a1837f0f4e044c3ee87c1044645f40b881210df603fc754403d82860bf4145824f06e201f405480fd04d60b3c04480c705fe0dfc3d38073027e35d46bb8d47007a049a09fc37f0f4e00cc128813f1bc6049c6f0413f8f4e06440938e9d0ea23b5c09f8eec83233bbc74f8ed91cfa04fe09f88a2824f3e2c3ea8809024e1c1c2908ea117e63b6a093cf8b0fb2221c63585651d31031e1bf8e351c66354c70f8dbd1c5a38841098031079e01cc0cb8191004e38dc2d187070cb6187427b8883109a2024028827b04f23d9c2198c6f0c761ff440e80c7045e0d8207ec127004e132c00640a980fa0bf405481270e0a2a72054c07d015200142af9295154502a617e807d009603f46f08e3314020bc4757400f801e02a20d5c00f05c501de03b81aa808b003c02240bd80ee02f2167c07708b50586007816080ab003c02a407580ee01d206ac00f01a9019e0078066838701dc0e140c780ee031a0bec00f02f9046603b8118812b01dc04a40d7801e035a12bc07704ad066603b819880cb01dc032422b801e08aa155c0770555062600781888593003c3f940a580ee0292161c0770c19074600781d0857f01dc1c042bd80ee15ca15dc0770cbd0ae6007894e856f003c20f42b1801e1bfa154c07708d50a1e03b8286817301dc05c42a7801e1b62027c077009d0a9603b8896853701dc477429980ee1dba149c07708a50a4603b88d8851b01dc4644289801e0a6205dc00f01750a1600785f8850701dc84f427d80ee0f5a13ac0770511043e007810e84d701dc2774263801e14da12ec00f0989094e0078532849f01dc616424180ee334a113c00f0721087e0078318805b003c016421b80ee269210bc0771321085603b89cc841f01dc4e5420d801e0c52104c0771369080603b89d683eb01dc4cd41f380ee26620ecc0771411075e03b89c8839f01dc4f4411780ee045a007c077001d060e0c18abd0a322aea077ceb51c5209746b540a987fa02a202dc05b0895011602280ee838347942a2417b80ee2bca07dca9302f62a42028c05101f61e520dfc027012506ce2578c668357268c83c89aa83431d5c0fa419386a210448a9816c815b064c08f80ad04b639ca056c0ad1b0a12946a54193832602b44358107019d064e08f824d1ce5062e01a83e2830713cc93d85190a3628720bfc443071205a20b7c9ad10b223ea09bc31f02fe19b2092c011043502c60b780b0823f02b46e184a51ca902f605e8ac7058602f4592411380823e2a038c8db042d009e03885b10dc2009c1a6832d0f121abc25d84850bde171c258920706920c0417a869300ee0dfc089807f09c20f2408f411385ea0c0403885b10dc2009c1a6832d09620dfc17f8afb02260a7405fc077017d))) (q (q (ReplayFast.packedGroup 6 0x8c05c80150069017e030808300be31fc03c40d1804e104405b90f88187009c04980d0817334cc6b68d5d0f3e35ba05bc37f01262fa2054c107039d029606d829c80d70e14554406585fa071a02ac875112a0a82029c2cb218a20bc1bc877b074214845f3805301e10116035804522fa02a2022c06b094201140328e4a808b01141818054813b0acc0d8875d2141011e02382c280ef0294027404781ee14a407f402b9a8e35d46a9802b1a6500b6197816d025204e48fd81d5077e0524065801f09f6011c10f802d20a205540f04047865e05b41bf8077023647ec1df8afb01960dc41cd8123003e1eb414780b9154e21043b686eb0d1607c4023407787062bea00fc12300fa078c0618fa100822a8c3bc809d0d4a02dc07a871d0e4a1c4c28a8371045a178c1448077214640e460b8a8b0e8618d4533801f0716105421280fb14f5027604e8aa881873e84070409d9f4203840f180c3013a283a061c07d01a6030c00940d39f422a4c04ecfa103c601f407080d31545005e00b809c822f005c08b4125802e1a4a05ec0170179048e00b8aa48243005c0e14119802e1caa08ac017033102c600b80b0821f005c0cd4109802e2352052c0170149041e00b8602820b005c15d4101802e0a6a07fc017052503de00b88bc81e7005c3c440ed802e0d5a070c0170519037600b82cc819f005c19c40ab802e40ea051c0170bdd020e00b821480f3005c1004061802e07d202fc01703b1016600b8ae8806b35e43838d74804735b46a38d5d1af203cc6b9400f801e005c0c0400f802e008a002c017000a033c6bb4005801e3b3400284851c6a00d41698ebc806b016406d800f1d9a00d4002848507be20f43ef8d9f00be3af40138e3503fe3bba02fc00f1d9a001424282d31c690016002800f00d2104c00b800f1d9a01a402c800d091212847738eef004e3ee41fe84db20a20a42007c0590b66419c7759295081601642d981a3002e00142af8ed300b201347738487099a017c148800f171d017e00b8bbb09ba410a02cc0511c6a01640138eef1d9a472c6f140599c6a005c02c8eeb00a2009c3d385b3009635dc3968e7d03261a4a02cc0171bc601440138eef0f4e16cc0258d770a2a12ac030872d000a092c73e903b02de0a4419f805e80a305b4025c017019d010e553828f09da11d200bcc6100860dfc14e8371052e09c4009807d00a20cbc1a880c903520bfc17e838300e606e41da882d104a21dc40c805900f2005c8f28b7f17421154025407980a20cbc7f7801723ca2ca4597845502ed01660e78fef03ad0146630801700b247940288013011a179c02781e3008201f456488290bd60a9403487e904ca01968b6806a80b307740de85eb01ba069a025c07320f2012c4b790c30a2a18840e984eb0266131a028c5eb0bce0382025ca35222241e2022c1cb00d5010e2f38051011a17542ef841100b2078c8f28017008603b42f5837f00f2028c63081a101ba01f40328083012e147410f81ab036e011407c80ab009622e2041c5eb00a2005c02c91e503c61044207808d18c2037403e81a7010502ae0358ebd0156072c2cb40a380b2014420885eb01ba069c03e8c61011a103c0f191e5002e0a2c041c1cd055610d202cc0510bd6009c02c802700a2005c19e816301ee020c03c816502ba0c2c04f827480a303fc02880270146005c04685eb23ca07e415280ad058503fe0df805081fb38d471387091c6d0386155808c80a305b409a80e10bd601440de40e18c86077c0b382b281af035c26a40db826a012417e817a81a7030c03940b78d4a03f204cc099017d02a603e8e2480d7077403e8eb480a71b3c06f402b8e0e12ac054402181b6003200ec4e9153d004e0878b5301fe2d2c0828101002614ac94a401381fe2d2c0878b530d6604048f28b510212067403e802100262c0453981ed028a2b440cf863501c1004e080802120ea1d3c103814b002600ac1c34013a0ea1d3c00e82070562233400980d300a500860838b55169a1ba4080809b0892042454491e516a2043c5a983f500e606e407f8b4b1272067403e8b47057a031466f8633016e0fac035841708322264448882310aa223492b843f0d120082087cfa10201042690885ed16a603fc5a5810589d2003207fc0ff0202067403e839d221e2d1c1f6810516a647945a882bd034a4152082c0ff251e040207fc0ff0bd6041415e808c820f0e140804105873a040207fc10101fe3e845a98a89027a1bd4034810481ff041c1a88a89020e0dfc197814d0202081c58083a500fa2d4c35a91e5073a04145a880ff168e0af403488b70c661bd42788893111e08dc17e88ab0dce0b6c16b888a820f04048d591e5019d0416080809b00e606e40ce91e5073a2d4466f8b46820306745a7808d0dde005c15f40ff96a20fd43b9815116a503f61bf825d1529022e1c1808a81eb0dfc1e840eb86fe2f8a068c37f0a0d031e2c381d081670b040e240a98b4e3e441c99086814f009c04d813500fa029c0548411029102a60028017014639cc16140a7819e0522020c27d0081027607a820e808307bc0208118812341840b9408f95f60492045c74506b20832040d1d3107d01c60bd829c8047008c552405d825e05ea011c2170596283a00bd1e5002e179c011805d010201c40de8027020902060a69093210901c62ef85eb0c82) (ReplayFast.packedGroup 6 0x43c00782c7058a01ec381808314b205d2019c02114b2007a018c015067a1fba017d093040e1bd408840078026003c087800702ee042200dc29f0035000600081e8805b000407e402b8002047a00cd109003100a615a8018804b0abc00c4023800238a2010c0011b79007e0008e22803b00046a9401780023892008c0011c6d002e0008e2c80131aec1854003800200a405a90591ca900061bf8009009605b4907801100e200040058009002e006c025920f03aa0074145824f00050076000800900960a5c005816d025200441df91fb002a005c010801b0b920ab40a0811d1176010c037400b801200548b6801c80070004001809c801301f40018075003e01d4002800b00620bfc00a80088017000c03a800b003f009c185400b80020d240098123065e0dc4018839b07060e6460a8297104a09c440c90c08013000c056917d128e043475440078026043c0078c7f024100061bf834d009609bc00080030012005400383030015002600f83048003012c00a82330002092c10e87dd1076012c03e8008801701f4000824b00960242004c9451ad500061bf80090066092c002821d002a1f743d2800101ce0952004c34d000e0024005804b04de007e024805c80170a74004c0150066092c08587d90ffe1f7441d87d5109a001c1cc800900920a2c005829f017e02248b788b11d2e0234073806280170d34025800904de1724145800700920e640018099049e1794101824880130d34025826f052e002411c827f02c1002614b838322fe09c41cd838d000e0c0c1b880150496033400580090119002e00c80330496042c3ec88870b4e0d346db8da71b3236cc3698105017a3e3c08187030165001e1a68050800700540058023003e000c17a82f3015a012c1bf808502261f7441d824b052a494c0ca81710b9246dc156813701561d2c10c40038496012c06585c9000e0dfc57d829d052a00940018118804b0a0c186401f8016012c00f802506fe0bcc17a8351067a0d24042803f029203cc009802b022a39cc06c401f869a008c005804b04de08ec00f86790b620dfc5f2820c803f002c186800b0046012c1378239003d00ae005909505de13244d980f914fe284c8af8373006d008e012837f0016012c17a82f3010a008c03e8e73010245f40b8803c804700941bf82f5010a0bcc005804b04960cec1a38269007a2bec14a85db0bca008c43888ed1366033a012c0250016001a012c00b00a20dfc01d8afb0505008e04f808b11b9007e1bf808e80170bdc17c82f122da00741bf800a803b012c077825b04b2061a005c04b007e01f46b58ddd000a39cc005401b877e006403e801d02d607f409a837f0026048c0a4801b00d201fc0228263005e030410d877b1f923194074401d877e2a9c0098019003e086c03581f7024600740398379072d00760fb8123003a014c039401da52a2a84080852b073a0074006401f803e01f41df8aa700322a8c10d84eb0246004c3bd845900aa3fac28a8183039244fc40f8b1b004a2aa200fc38501c2023200cc0190056008c570801f14d213a41a68207010e3f2c571402b95d6007c2f68a688047007c9088a68803f092c00f8bd500fa008c039802b15ce2bac2768ae109d62b8c0a6802d15be2d940258aeb003e08140158ae7004601cc03e84eb09da2b8c5709049029a450c121812b027600b456f83fd21f6168405d806700720284118402d8412016406290391186146c1f6866f15c900ae371801e80470e3c00fc07d002600641c28aed005601cc862882b112a20bc1bf800500b21dec10481f7074229a400f8adf073a02347d08ae315d60cdc3598022803f115c00f402b8136006602c820900322b9a011c0df02590086010803b0606005c00a804b019601f455388050da6247a010c011026a079200fc63310a1005e025837f02da004400f80170e2644f4010859502b6008c14a829d230e035c0bd40238cce005c0a8807d0d9a00541cc82f7018e19c40f382a905062cf408b402182da007c2f6807d0bae0dfc00a828500420a7414b82f70502201402d81530059005e1bf8303002d00860b685ed0bc60dfc0088021003e008c145809702f604bc298402380220a540da82f700ca09041bb805a80430a141bf801100420c0c1058294804333a43898020803f17b42eb85e3002a1d543ae86b90dae1af400f825280430a1c1cc81b7035d007e0a88bd5002201f41bf81e302ae075400f82872032032c14e802114c605040d6401781aa0c4414a4015804600542088767002a1044015802307360e641c185ed06fe102c049829704e205a401a91fb011a0b0c03b804f01ee03fc02388b309da005a01ac37f052e02bc8008129040e08f402681bb062d00ae00a8411005605b4011837f0606024c14b402b802a076c011828b002a0dfc2d9841101ba02ac05882a70059008e01d80150822483c04a4015811a16cc0688125004e0dfc2058411016e024c696829d052e0e0c01a801501ce039469c8d411a6234bc69f85a3049a170402b8559083634ec14f917e802b001411a85a300be008c05c80150055017e0718d8d0e5a365201ac41108160dfc01385b301a2049405b809301860a5c14e838302d209c40d480c901d634b4197805f00fa001405486130c2a00d439a834d1f7e01b40518e2b1c2638dc71187a10b760f3410890ce806b)) (q (ReplayFast.packedGroup 3 0xbdc00f400382da00061a4804b06fe000405282fd0003029c0138015000200ac002837f052a17942ed833b061621c4264800c8003009c00a837f00021b3403e80030042008c008802d20b5000e013801505e2000a002c027002a0bc403e8003804600cc0084001804e005401580dd06fe0cf4000803b001a132c264800917ba04540058021000a008c008802d04bd0006013801500560dfc04282f100060004076803300450006013801500560dfc04282f10006004c1cd857707060dc484980f3065e00bc02083b9104a20ac40c889500620004091801b005200640128631054a09c4003865c8003004c0b880010066) (ReplayFast.packedGroup 1 0x258001000605b409c822b06fe01c2001c07d00060c0c0018001002a0dfc0428017003a008c00886d322ca128441c888122aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24316 : (runProg 6 (evenMask 217) (s24316,get4 s24316 0) p24316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108 h116
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24316 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3550,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z788 79),Z4894,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1798 100),Z6080,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2732 113),Z7128,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3774,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u86 Z1053 86),Z5253,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2134,Z6286,Z2134,Z2134⟩,⟨(R u113 Z2956 113),Z7321,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4206,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1330 90),(R (R Z5599 u38 38) u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2328,Z6580,Z2328,Z2328⟩,⟨Z3177,Z7604,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),Z4692,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5796 u38 38) u102 102),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2524 49),(R Z6822 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3602,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z887 u22 22),Z5091,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1896 u38 38),Z6146,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2781,(R Z7194 u82 82),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z238 65),Z3845,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1130,(R (R Z5280 u38 38) u102 102),Z1130,Z1130⟩,⟨(R u44 Z2150 44),(R (R Z6375 u88 88) u104 104),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3002,(R Z7410 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4456,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1375,Z5656,Z1375,Z1375⟩,⟨Z2358,Z6670,Z2358,Z2358⟩,⟨Z3215,Z7706,Z3215,Z3215⟩⟩,⟨⟨Z694,Z4772,Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5813 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,(R Z6958 u88 88),Z2541,Z2541⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z964,(R (R Z5157 u38 38) u102 102),Z964,Z964⟩,⟨Z2015,(R Z6195 u82 82),Z2015,Z2015⟩,⟨(R u127 Z2840 127),(R Z7226 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1191,Z5309,Z1191,Z1191⟩,⟨Z2182,Z6444,Z2182,Z2182⟩,⟨(R u127 Z3056 127),(R Z7512 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4538,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u76 Z1426 76),Z5702,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2396 u102 102),Z6730,(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 Z3237 63)⟩,⟨⟨Z722,Z4827,Z722,Z722⟩,⟨(R Z1654 u88 88),Z5847,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2610 49),(R Z7042 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3703,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z992 u52 52),Z5192,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z2084,(R Z6231 u82 82),Z2084,Z2084⟩,⟨(R u116 Z2886 116),(R Z7282 u82 82),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z365,Z4122,Z365,Z365⟩,⟨(R u90 Z1264 90),(R (R Z5474 u38 38) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2238 u108 108),Z6540,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u116 Z3112 116),(R (R Z7550 u88 88) u104 104),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4620 u38 38) u102 102),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1470,Z5736,Z1470,Z1470⟩,⟨(R u44 Z2471 44),Z6769,(R u44 Z2471 44),(R u44 Z2471 44)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z750 79),(R (R Z4871 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5982,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u116 Z2686 116),(R Z7091 u88 88),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3559,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z792 79),Z4902,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1817,(R Z6102 u82 82),Z1817,Z1817⟩,⟨(R u113 Z2743 113),Z7144,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z194,Z3814,Z194,Z194⟩,⟨Z1075,(R (R Z5259 u38 38) u102 102),Z1075,Z1075⟩,⟨(R u44 Z2138 44),Z6310,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2976,Z7361,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z434 65),Z4238,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5617 u38 38) u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2339,Z6608,Z2339,Z2339⟩,⟨Z3195,Z7629,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z658 79),Z4716,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1534 86),(R (R Z5800 u38 38) u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2528 113),(R Z6884 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,(R (R Z5118 u38 38) u102 102),Z924,Z924⟩,⟨(R Z1918 u102 102),Z6166,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u86 Z2792 86),(R (R Z7205 u82 82) u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z249,Z3854,Z249,Z249⟩,⟨Z1154,(R (R Z5284 u38 38) u102 102),Z1154,Z1154⟩,⟨Z2154,(R Z6388 u88 88),Z2154,Z2154⟩,⟨(R u90 Z3007 90),(R Z7491 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R (R Z4480 u38 38) u102 102),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1390,(R (R Z5672 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2367,Z6710,Z2367,Z2367⟩,⟨Z3221,Z7722,Z3221,Z3221⟩⟩,⟨⟨Z702,Z4778,Z702,Z702⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5817,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6975 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R (R Z5161 u38 38) u102 102),Z969,Z969⟩,⟨(R Z2024 u104 104),(R Z6202 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2849 127),(R Z7236 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3927,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1201,(R (R Z5445 u38 38) u102 102),Z1201,Z1201⟩,⟨(R Z2186 u108 108),Z6456,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3063 127),(R Z7525 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4594 u38 38) u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5718 u38 38) u102 102),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2400 u102 102),Z6737,(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z730 15),(R (R Z4840 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1659,Z5859,Z1659,Z1659⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7047 u82 82),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3456⟩⟩,⟨⟨⟨Z141,Z3729,Z141,Z141⟩,⟨(R u116 Z1005 116),(R (R Z5213 u38 38) u102 102),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2107,Z6242,Z2107,Z2107⟩,⟨(R u49 Z2920 49),Z7299,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z374,(R (R Z4154 u38 38) u102 102),Z374,Z374⟩,⟨(R u90 Z1271 90),(R (R Z5478 u38 38) u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u44 Z2245 44),Z6546,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3127 63),(R Z7556 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4638,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1495,Z5748,Z1495,Z1495⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6794 u88 88),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3264⟩,⟨⟨(R u79 Z754 79),(R (R Z4875 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1753 100),Z6027,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u116 Z2691 116),Z7097,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5064 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z6114 u88 88),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2753,Z7169,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z213 1),Z3827,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1122 86),Z5263,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2142,Z6336,Z2142,Z2142⟩,⟨(R Z2989 u26 26),Z7376,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),Z4356,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,(R (R Z5623 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2345,Z6628,Z2345,Z2345⟩,⟨Z3200,Z7650,Z3200,Z3200⟩⟩,⟨⟨Z678,Z4751,Z678,Z678⟩,⟨(R u90 Z1539 90),(R (R Z5804 u38 38) u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2532 113),(R Z6908 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z938,Z5131,Z938,Z938⟩,⟨Z1923,(R Z6174 u82 82),Z1923,Z1923⟩,⟨Z2806,(R (R Z7209 u82 82) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3866,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1177 u88 88),Z5295,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2168,Z6402,Z2168,Z2168⟩,⟨Z3018,(R Z7500 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z495 90),Z4498,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1399,(R (R Z5677 u38 38) u102 102),Z1399,Z1399⟩,⟨Z2380,Z6715,Z2380,Z2380⟩,⟨Z3225,Z7740,Z3225,Z3225⟩⟩,⟨⟨Z712,Z4801,Z712,Z712⟩,⟨Z1606,Z5826,Z1606,Z1606⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6992,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3668,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z973,Z5166,Z973,Z973⟩,⟨Z2029,(R (R Z6208 u82 82) u104 104),Z2029,Z2029⟩,⟨Z2859,(R Z7251 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z340 79),Z4006,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1205 u22 22),(R (R Z5455 u38 38) u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2193 44),Z6497,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u44 Z3083 44),(R (R Z7532 u88 88) u104 104),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4602 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5722 u38 38) u102 102),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6748 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z742 79),Z4852,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5870,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z7057,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3464⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3756,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1023,Z5235,Z1023,Z1023⟩,⟨Z2113,Z6256,Z2113,Z2113⟩,⟨(R u49 Z2932 49),(R Z7310 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4168,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1315 90),Z5493,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),Z6555,(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨(R u127 Z3152 127),Z7568,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4660,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1500,Z5752,Z1500,Z1500⟩,⟨(R u49 Z2509 49),(R (R Z6799 u88 88) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z760 15),Z4883,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1783,(R Z6036 u82 82),Z1783,Z1783⟩,⟨Z2700,Z7107,Z2700,Z2700⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5069,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1886,Z6130,Z1886,Z1886⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7180 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5267,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2146,(R Z6362 u88 88),Z2146,Z2146⟩,⟨Z2994,(R Z7403 u88 88),Z2994,Z2994⟩⟩,⟨⟨Z455,(R (R Z4436 u38 38) u102 102),Z455,Z455⟩,⟨Z1361,Z5636,Z1361,Z1361⟩,⟨Z2351,Z6660,Z2351,Z2351⟩,⟨Z3209,Z7696,Z3209,Z3209⟩⟩,⟨⟨Z688,Z4764,Z688,Z688⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z5808 u38 38) u102 102),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2536 113),(R Z6949 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z949,Z5140,Z949,Z949⟩,⟨Z1990,(R Z6184 u82 82),Z1990,Z1990⟩,⟨(R u63 Z2824 63),(R Z7217 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u86 Z285 86),Z3875,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1187,Z5302,Z1187,Z1187⟩,⟨Z2172,Z6416,Z2172,Z2172⟩,⟨(R u127 Z3045 127),(R Z7504 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R (R Z4517 u38 38) u102 102),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5684,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2387,Z6722,Z2387,Z2387⟩,⟨Z3229,Z7758,Z3229,Z3229⟩⟩,⟨⟨Z717,Z4807,Z717,Z717⟩,⟨Z1629,Z5836,Z1629,Z1629⟩,⟨(R u113 Z2575 113),(R Z7018 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3690,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z981,Z5179,Z981,Z981⟩,⟨Z2050,(R Z6220 u82 82),Z2050,Z2050⟩,⟨(R Z2882 u52 52),(R Z7259 u82 82),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u79 Z346 79),Z4024,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1256 u26 26),Z5461,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2229,Z6534,Z2229,Z2229⟩,⟨Z3101,(R Z7544 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4610 u38 38) u102 102),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1452,Z5728,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6757 u82 82) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z746 79),Z4857,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5958,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 Z2682 116),(R Z7083 u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3491⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3763,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R Z1046 u22 22),Z5246,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2121,Z6270,Z2121,Z2121⟩,⟨(R u113 Z2947 113),(R Z7314 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,Z4184,Z406,Z406⟩,⟨(R u90 Z1321 90),Z5507,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2318,Z6564,Z2318,Z2318⟩,⟨(R u127 Z3163 127),Z7587,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4676,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1516,(R (R Z5792 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u49 Z2514 49),(R Z6805 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z767 15),Z4889,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1788 u36 36),Z6062,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2717 49),(R Z7121 u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3553,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4899,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u100 Z1799 100),Z6088,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2733 113),Z7131,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3810,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u86 Z1057 86),Z5255,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2135,Z6290,Z2135,Z2135⟩,⟨(R u113 Z2958 113),Z7324,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4210,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1333 90),Z5601,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2329,Z6588,Z2329,Z2329⟩,⟨Z3182,Z7611,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z648 79),Z4696,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5797 u38 38) u102 102),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2525 113),Z6835,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5093 u38 38) u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1897,Z6147,Z1897,Z1897⟩,⟨(R u86 Z2783 86),(R (R Z7202 u82 82) u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1141,(R (R Z5281 u38 38) u102 102),Z1141,Z1141⟩,⟨(R u44 Z2151 44),(R Z6378 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3003,Z7412,Z3003,Z3003⟩⟩,⟨⟨(R Z484 u26 26),Z4458,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1382,Z5659,Z1382,Z1382⟩,⟨Z2360,Z6672,Z2360,Z2360⟩,⟨Z3217,Z7708,Z3217,Z3217⟩⟩,⟨⟨Z695,Z4773,Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5814 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),Z6961,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z965,(R (R Z5158 u38 38) u102 102),Z965,Z965⟩,⟨Z2016,(R Z6196 u82 82),Z2016,Z2016⟩,⟨(R u127 Z2841 127),(R Z7228 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3882,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1192,Z5312,Z1192,Z1192⟩,⟨(R Z2183 u108 108),Z6446,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3057 127),(R (R Z7515 u88 88) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,Z4542,Z512,Z512⟩,⟨(R u76 Z1428 76),Z5704,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2397,(R Z6731 u82 82),Z2397,Z2397⟩,(R u63 Z3238 63)⟩,⟨⟨Z723,(R (R Z4829 u38 38) u102 102),Z723,Z723⟩,⟨Z1655,Z5848,Z1655,Z1655⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7043 u82 82),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3704,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z995 u52 52),Z5209,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2095,(R Z6232 u82 82),Z2095,Z2095⟩,⟨(R u116 Z2896 116),(R Z7292 u82 82),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z366,Z4138,Z366,Z366⟩,⟨(R u90 Z1265 90),(R (R Z5475 u38 38) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2240 u108 108),(R Z6542 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u116 Z3115 116),(R (R Z7551 u88 88) u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u76 Z605 76),Z4630,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1471,Z5737,Z1471,Z1471⟩,⟨Z2478,(R Z6772 u104 104),Z2478,Z2478⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z751 79),(R (R Z4872 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1736 u36 36),Z5990,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u116 (R u100 Z2687 100) 116),(R Z7093 u88 88),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3560,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),Z5060,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z6104 u82 82),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u113 Z2744 113),(R Z7157 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3816,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1110 86),Z5260,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 Z2139 44),Z6312,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2977,Z7371,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z437 65),Z4240,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z5618 u38 38) u102 102),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2342,Z6614,Z2342,Z2342⟩,⟨Z3196,Z7632,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z659 79),Z4720,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u86 Z1535 86),(R (R Z5801 u38 38) u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2529 113),Z6890,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,Z5120,Z934,Z934⟩,⟨(R Z1919 u102 102),Z6168,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u86 Z2794 86),(R (R Z7206 u82 82) u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R Z268 u22 22),Z3860,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1167,Z5288,Z1167,Z1167⟩,⟨Z2155,(R Z6398 u88 88),Z2155,Z2155⟩,⟨(R u90 Z3009 90),(R (R Z7494 u88 88) u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u76 Z489 76),Z4482,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1392,(R (R Z5673 u38 38) u102 102),Z1392,Z1392⟩,⟨Z2375,Z6712,Z2375,Z2375⟩,⟨Z3222,Z7728,Z3222,Z3222⟩⟩,⟨⟨Z706,Z4780,Z706,Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5819,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),Z6983,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z970,(R (R Z5162 u38 38) u102 102),Z970,Z970⟩,⟨(R Z2025 u104 104),(R Z6204 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2850 127),(R Z7237 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z3939 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1202,Z5447,Z1202,Z1202⟩,⟨(R Z2188 u108 108),Z6470,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3068,(R Z7527 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4596 u38 38) u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u90 Z1433 90),(R (R Z5719 u38 38) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2401,Z6738,Z2401,Z2401⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z732 15),Z4845,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5862,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),(R Z7051 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3458⟩⟩,⟨⟨⟨Z153,Z3732,Z153,Z153⟩,⟨(R u116 Z1006 116),Z5215,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2108,Z6246,Z2108,Z2108⟩,⟨(R u49 Z2921 49),(R Z7307 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z377,(R (R Z4156 u38 38) u102 102),Z377,Z377⟩,⟨Z1277,(R (R Z5479 u38 38) u102 102),Z1277,Z1277⟩,⟨(R u44 Z2248 44),Z6547,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3128 63),(R Z7562 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4646,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1496,Z5749,Z1496,Z1496⟩,⟨(R Z2503 u108 108),(R Z6796 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z755 79),Z4876,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1763 u102 102),Z6030,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 (R u100 Z2692 100) 116),Z7098,(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5066,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6118,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2755,(R (R Z7174 u82 82) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z221 65),Z3828,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5264,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2143,Z6348,Z2143,Z2143⟩,⟨(R Z2990 u26 26),(R Z7399 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),Z4422,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1345,(R (R Z5624 u38 38) u102 102),Z1345,Z1345⟩,⟨Z2347,(R Z6632 u104 104),Z2347,Z2347⟩,⟨Z3201,Z7688,Z3201,Z3201⟩⟩,⟨⟨Z679,Z4756,Z679,Z679⟩,⟨(R u86 Z1540 86),(R (R Z5805 u38 38) u102 102),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2533 113),(R Z6911 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z939,Z5134,Z939,Z939⟩,⟨Z1977,(R Z6176 u82 82),Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R (R Z7211 u82 82) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3868,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),Z5296,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2169,Z6408,Z2169,Z2169⟩,⟨(R u63 Z3024 63),(R Z7501 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4500,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1401,(R (R Z5678 u38 38) u102 102),Z1401,Z1401⟩,⟨Z2381,(R Z6717 u88 88),Z2381,Z2381⟩,⟨Z3226,Z7742,Z3226,Z3226⟩⟩,⟨⟨Z713,Z4802,Z713,Z713⟩,⟨Z1617,Z5827,Z1617,Z1617⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6993,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z975,Z5173,Z975,Z975⟩,⟨Z2038,(R Z6210 u82 82),Z2038,Z2038⟩,⟨Z2862,(R Z7255 u82 82),Z2862,Z2862⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4014 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1208 u22 22),Z5457,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u44 Z2197 44),Z6510,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u44 Z3087 44),(R Z7537 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4604 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u76 Z1437 76),(R (R Z5723 u38 38) u102 102),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6750 u82 82) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z743 79),Z4853,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5914,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 Z2678 116),Z7058,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3465⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3759,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1037,(R (R Z5238 u38 38) u102 102),Z1037,Z1037⟩,⟨Z2115,Z6258,Z2115,Z2115⟩,⟨(R u113 Z2940 113),(R Z7311 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4170,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1317 90),Z5496,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2295,Z6556,Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z7572,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,Z4664,Z618,Z618⟩,⟨Z1503,(R (R Z5789 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u49 Z2510 49),(R Z6800 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z761 15),Z4885,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1784,Z6038,Z1784,Z1784⟩,⟨(R u49 Z2706 49),Z7118,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5071,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1892 u38 38),Z6132,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7181 u82 82) u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3832,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5277 u38 38) u102 102),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u44 Z2147 44),(R Z6363 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u90 Z2995 90),(R (R Z7404 u88 88) u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z459,Z4438,Z459,Z459⟩,⟨Z1364,Z5648,Z1364,Z1364⟩,⟨Z2352,Z6666,Z2352,Z2352⟩,⟨Z3211,Z7697,Z3211,Z3211⟩⟩,⟨⟨Z689,Z4765,Z689,Z689⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z5810 u38 38) u102 102),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2537 113),(R (R Z6952 u88 88) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z950,Z5141,Z950,Z950⟩,⟨Z1999,(R Z6186 u82 82),Z1999,Z1999⟩,⟨(R u63 Z2826 63),(R Z7218 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z287 86),Z3878,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1188,Z5303,Z1188,Z1188⟩,⟨Z2179,Z6420,Z2179,Z2179⟩,⟨(R u127 Z3049 127),(R (R Z7505 u88 88) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4518 u38 38) u102 102),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u90 Z1422 90),Z5692,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2390,Z6723,Z2390,Z2390⟩,⟨(R u63 Z3232 63),Z7765,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z718,Z4809,Z718,Z718⟩,⟨Z1630,Z5839,Z1630,Z1630⟩,⟨Z2594,(R Z7037 u82 82),Z2594,Z2594⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z982,Z5183,Z982,Z982⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6226 u82 82),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2883,(R Z7264 u82 82),Z2883,Z2883⟩⟩,⟨⟨Z349,Z4034,Z349,Z349⟩,⟨(R Z1259 u26 26),Z5462,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2230,Z6536,Z2230,Z2230⟩,⟨(R u116 Z3106 116),(R Z7545 u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4612 u38 38) u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1454,Z5731,Z1454,Z1454⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6760 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z747 79),(R (R Z4868 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,(R Z5962 u82 82),Z1712,Z1712⟩,⟨(R u116 (R u100 Z2683 100) 116),(R Z7084 u88 88),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,Z3493⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3764,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1048 u22 22),Z5247,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2130,Z6272,Z2130,Z2130⟩,⟨(R u113 Z2952 113),(R Z7316 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4186,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1324 90),Z5587,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2319,Z6566,Z2319,Z2319⟩,⟨(R u127 Z3164 127),Z7588,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4678,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5793 u38 38) u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2515 49),Z6817,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z768 15),Z4890,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1789 u36 36),Z6063,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2719 49),Z7122,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3555,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4900,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u100 Z1800 100),Z6098,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2738 113),Z7133,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3811,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u86 Z1058 86),Z5256,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2136,Z6292,Z2136,Z2136⟩,⟨Z2961,Z7331,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4218 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5604,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2330,Z6599,Z2330,Z2330⟩,⟨Z3184,(R Z7617 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z656 79),Z4710,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1532 90),(R (R Z5798 u38 38) u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2526 113),Z6847,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z5095,Z917,Z917⟩,⟨Z1911,Z6155,Z1911,Z1911⟩,⟨(R u86 Z2788 86),(R (R Z7203 u82 82) u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z244,Z3848,Z244,Z244⟩,⟨Z1142,(R (R Z5282 u38 38) u102 102),Z1142,Z1142⟩,⟨(R u44 Z2152 44),(R Z6380 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u90 Z3004 90),Z7422,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4470,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1388,Z5660,Z1388,Z1388⟩,⟨Z2361,Z6696,Z2361,Z2361⟩,⟨Z3219,(R Z7714 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z696,(R (R Z4775 u38 38) u102 102),Z696,Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5815 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),Z6970,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z966,(R (R Z5159 u38 38) u102 102),Z966,Z966⟩,⟨Z2019,(R Z6198 u82 82),Z2019,Z2019⟩,⟨(R u127 Z2846 127),(R Z7229 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3885,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1199,Z5431,Z1199,Z1199⟩,⟨(R Z2184 u108 108),Z6448,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3061 127),(R Z7518 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4550,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1430 76),Z5707,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2398 u102 102),Z6732,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u15 Z726 15),Z4836,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1656 u88 88),Z5849,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7044 u82 82),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3706,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z996 u52 52),Z5210,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z2096,Z6234,Z2096,Z2096⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7293 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z369,Z4142,Z369,Z369⟩,⟨(R u90 Z1267 90),(R (R Z5476 u38 38) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2241,(R Z6544 u104 104),Z2241,Z2241⟩,⟨(R Z3120 u108 108),(R Z7553 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 Z608 76),Z4634,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1490,Z5740,Z1490,Z1490⟩,⟨Z2496,Z6775,Z2496,Z2496⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z752 79),(R (R Z4873 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1737 u38 38),Z6016,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R u100 Z2689 100) 116),(R Z7094 u88 88),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3561,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z794 79),Z5061,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1848 100),Z6106,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2745 113),Z7159,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3823,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1111 86),Z5261,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u44 Z2140 44),Z6326,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2986,Z7373,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4334 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R (R Z5621 u38 38) u102 102),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2343,Z6616,Z2343,Z2343⟩,⟨Z3197,(R Z7636 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z660 79),Z4722,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R Z5802 u38 38) u102 102),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2530 113),(R (R Z6903 u82 82) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,Z5125,Z935,Z935⟩,⟨(R Z1920 u102 102),(R Z6170 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u86 Z2797 86),(R (R Z7207 u82 82) u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3861,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1168,Z5292,Z1168,Z1168⟩,⟨Z2156,(R Z6399 u88 88),Z2156,Z2156⟩,⟨(R u90 Z3010 90),(R Z7495 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z491 90),Z4488,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1393,(R (R Z5674 u38 38) u102 102),Z1393,Z1393⟩,⟨Z2377,Z6713,Z2377,Z2377⟩,⟨Z3223,Z7733,Z3223,Z3223⟩⟩,⟨⟨Z707,Z4781,Z707,Z707⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5820,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),Z6986,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,(R (R Z5163 u38 38) u102 102),Z971,Z971⟩,⟨(R Z2027 u104 104),(R (R Z6206 u82 82) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2852 127),(R Z7244 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3978,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1203 u22 22),Z5451,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 Z2191 44),Z6490,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3071,(R Z7529 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4598 u38 38) u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u90 (R u76 Z1434 76) 90),(R (R Z5720 u38 38) u102 102),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6741 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z735 15),Z4846,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5864,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),(R Z7052 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3460⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3735,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u116 Z1016 116),Z5218,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2110,Z6250,Z2110,Z2110⟩,⟨(R u49 Z2927 49),(R Z7308 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z378,Z4158,Z378,Z378⟩,⟨Z1280,(R (R Z5480 u38 38) u102 102),Z1280,Z1280⟩,⟨(R u44 Z2254 44),Z6548,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3140 63),(R Z7563 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4652,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1497,Z5750,Z1497,Z1497⟩,⟨(R Z2504 u104 104),(R Z6797 u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z757 79),Z4879,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,Z6032,Z1765,Z1765⟩,⟨(R u116 (R u100 Z2693 100) 116),Z7101,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5067,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,Z6122,Z1871,Z1871⟩,⟨Z2764,(R Z7176 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z225 65),Z3829,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z5265,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2144,(R Z6354 u88 88),Z2144,Z2144⟩,⟨(R Z2991 u26 26),(R Z7400 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),Z4426,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1355,Z5626,Z1355,Z1355⟩,⟨Z2348,(R Z6640 u104 104),Z2348,Z2348⟩,⟨Z3203,Z7691,Z3203,Z3203⟩⟩,⟨⟨Z683,Z4757,Z683,Z683⟩,⟨(R u86 Z1541 86),(R (R Z5806 u38 38) u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2534 113),(R Z6918 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,Z5136,Z940,Z940⟩,⟨Z1978,(R (R Z6178 u82 82) u88 88),Z1978,Z1978⟩,⟨(R u63 Z2815 63),(R (R Z7213 u82 82) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z276 86),Z3873,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1180 u88 88),Z5299,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2170,Z6410,Z2170,Z2170⟩,⟨(R u63 Z3025 63),(R Z7502 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4502,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1403,(R (R Z5679 u38 38) u102 102),Z1403,Z1403⟩,⟨Z2384,Z6719,Z2384,Z2384⟩,⟨Z3227,(R Z7752 u104 104),Z3227,Z3227⟩⟩,⟨⟨Z714,(R (R Z4804 u38 38) u102 102),Z714,Z714⟩,⟨Z1627,Z5833,Z1627,Z1627⟩,⟨(R u113 Z2572 113),Z6995,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z976,Z5174,Z976,Z976⟩,⟨Z2039,(R Z6212 u82 82),Z2039,Z2039⟩,⟨Z2875,(R Z7256 u82 82),Z2875,Z2875⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4016 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1235,Z5458,Z1235,Z1235⟩,⟨(R u44 Z2198 44),Z6512,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3093 u52 52),(R (R Z7539 u88 88) u104 104),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4606 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u76 Z1439 76),(R (R Z5724 u38 38) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6752 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z744 79),Z4855,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5915,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u100 Z2679 100) 116),Z7071,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,Z3488⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3761,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1044 u22 22),Z5240,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2116,Z6262,Z2116,Z2116⟩,⟨(R u113 Z2943 113),(R Z7312 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4174,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1318 90),Z5499,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2300,Z6562,Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z7577,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4668,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,(R (R Z5790 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2511 49),(R Z6802 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z762 15),Z4886,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1786 u36 36),(R Z6046 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2707 49),Z7119,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z5072,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1893 u38 38),Z6134,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7184 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3842,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R Z5278 u38 38) u102 102),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u44 Z2148 44),(R (R Z6373 u88 88) u104 104),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u90 Z2998 90),(R Z7407 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4450,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1366,(R (R Z5654 u38 38) u102 102),Z1366,Z1366⟩,⟨Z2354,Z6668,Z2354,Z2354⟩,⟨Z3213,Z7699,Z3213,Z3213⟩⟩,⟨⟨Z690,Z4769,Z690,Z690⟩,⟨(R u90 Z1545 90),(R (R Z5811 u38 38) u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2538 113),(R Z6955 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z960,Z5144,Z960,Z960⟩,⟨Z2001,(R Z6190 u82 82),Z2001,Z2001⟩,⟨(R u127 Z2834 127),(R Z7221 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3879,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1189,Z5306,Z1189,Z1189⟩,⟨Z2180,(R Z6424 u104 104),Z2180,Z2180⟩,⟨(R u127 Z3050 127),(R Z7510 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R (R Z4520 u38 38) u102 102),(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5694,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2393,Z6727,Z2393,Z2393⟩,⟨(R u63 Z3234 63),Z7768,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z719,Z4810,Z719,Z719⟩,⟨Z1631,Z5843,Z1631,Z1631⟩,⟨(R u49 Z2606 49),(R (R Z7039 u82 82) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3696,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z984,Z5186,Z984,Z984⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6228 u82 82),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2884 u52 52),(R Z7266 u82 82),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z353,Z4036,Z353,Z353⟩,⟨(R Z1260 u26 26),Z5463,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2236 u108 108),Z6538,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u116 Z3108 116),(R (R Z7546 u88 88) u104 104),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4616 u38 38) u102 102),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1464,Z5734,Z1464,Z1464⟩,⟨Z2454,(R Z6765 u88 88),Z2454,Z2454⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z748 79),(R (R Z4869 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5966,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u116 Z2684 116),(R Z7085 u88 88),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3495⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3765,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u86 Z1051 86),(R (R Z5249 u38 38) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2131,Z6278,Z2131,Z2131⟩,⟨(R u113 Z2953 113),(R Z7318 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4194,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1326 90),(R (R Z5589 u38 38) u102 102),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2326,Z6567,Z2326,Z2326⟩,⟨(R u127 Z3165 127),Z7591,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4680,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5794 u38 38) u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2518 49),Z6818,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4891,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1796 100),Z6064,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2727 113),Z7126,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3557,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4901,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1808,Z6100,Z1808,Z1808⟩,⟨(R u113 Z2739 113),Z7136,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3813,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u86 Z1059 86),Z5257,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u44 Z2137 44),Z6300,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2965,(R Z7336 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z429,Z4234,Z429,Z429⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5607,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2338,Z6600,Z2338,Z2338⟩,⟨Z3194,Z7622,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z657 79),Z4712,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1533 90),(R (R Z5799 u38 38) u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2527 113),(R Z6865 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,Z5116,Z922,Z922⟩,⟨Z1912,Z6162,Z1912,Z1912⟩,⟨Z2790,(R (R Z7204 u82 82) u88 88),Z2790,Z2790⟩⟩,⟨⟨Z247,Z3849,Z247,Z247⟩,⟨Z1153,(R (R Z5283 u38 38) u102 102),Z1153,Z1153⟩,⟨Z2153,(R Z6386 u88 88),Z2153,Z2153⟩,⟨Z3005,(R Z7490 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4478 u38 38) u102 102),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1389,Z5661,Z1389,Z1389⟩,⟨Z2364,Z6700,Z2364,Z2364⟩,⟨Z3220,Z7719,Z3220,Z3220⟩⟩,⟨⟨Z697,Z4777,Z697,Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5816 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),Z6972,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z967,(R (R Z5160 u38 38) u102 102),Z967,Z967⟩,⟨Z2022,(R Z6200 u82 82),Z2022,Z2022⟩,⟨(R u127 Z2847 127),(R (R Z7231 u82 82) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3886,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1200,Z5443,Z1200,Z1200⟩,⟨(R Z2185 u108 108),Z6454,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z7524 u88 88) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4592 u38 38) u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u90 Z1431 90),(R (R Z5717 u38 38) u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2399 u102 102),(R Z6734 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u15 Z728 15),Z4838,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1657 u88 88),Z5858,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z7046 u82 82) u104 104),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3452⟩⟩,⟨⟨⟨Z139,Z3726,Z139,Z139⟩,⟨Z1004,Z5211,Z1004,Z1004⟩,⟨Z2104,(R Z6238 u88 88),Z2104,Z2104⟩,⟨Z2912,Z7296,Z2912,Z2912⟩⟩,⟨⟨Z372,Z4146,Z372,Z372⟩,⟨(R u90 Z1268 90),(R (R Z5477 u38 38) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2243 44),Z6545,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3124,(R Z7555 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z612 76),Z4636,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1494,Z5743,Z1494,Z1494⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6793 u88 88),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z753 79),(R (R Z4874 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1752 100),Z6026,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u116 (R u100 Z2690 100) 116),Z7095,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5062,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6110,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2750,Z7162,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z211 1),Z3826,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u86 Z1112 86),Z5262,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2141,Z6328,Z2141,Z2141⟩,⟨(R Z2988 u26 26),Z7375,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4336 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,(R (R Z5622 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2344,Z6626,Z2344,Z2344⟩,⟨Z3198,Z7643,Z3198,Z3198⟩⟩,⟨⟨Z671,Z4732,Z671,Z671⟩,⟨(R u90 Z1538 90),(R (R Z5803 u38 38) u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2531 113),(R Z6905 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z937,(R (R Z5129 u38 38) u102 102),Z937,Z937⟩,⟨(R Z1922 u102 102),(R Z6172 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2800 u102 102),(R (R (R Z7208 u82 82) u88 88) u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3864,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1176 u88 88),Z5294,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2167,(R Z6400 u88 88),Z2167,Z2167⟩,⟨Z3012,(R Z7497 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z492,Z4492,Z492,Z492⟩,⟨Z1394,(R (R Z5676 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2378,(R Z6714 u82 82),Z2378,Z2378⟩,⟨Z3224,Z7735,Z3224,Z3224⟩⟩,⟨⟨Z708,Z4782,Z708,Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5821,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6988,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3378⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨Z972,(R (R Z5164 u38 38) u102 102),Z972,Z972⟩,⟨(R Z2028 u104 104),(R (R Z6207 u82 82) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2855,(R Z7248 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z335 79),Z3982,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1204 u22 22),Z5453,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2192 44),Z6494,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u44 Z3074 44),(R Z7530 u88 88),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4600 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1435 90),(R (R Z5721 u38 38) u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6747,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z741 15),(R (R Z4850 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5865,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R Z7054 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3462⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3739,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5219,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2112,Z6254,Z2112,Z2112⟩,⟨(R u49 Z2930 49),(R Z7309 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z400 u88 88),Z4164,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1287,Z5491,Z1287,Z1287⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z6554,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R u127 Z3151 127),(R Z7566 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4658,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1499,Z5751,Z1499,Z1499⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6798 u88 88),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,(R u63 Z3267 63)⟩,⟨⟨Z758,Z4882,Z758,Z758⟩,⟨Z1782,(R Z6034 u82 82),Z1782,Z1782⟩,⟨(R u116 Z2695 116),Z7106,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5068,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1885,Z6126,Z1885,Z1885⟩,⟨(R Z2775 u22 22),(R Z7178 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5266,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2145,(R Z6358 u88 88),Z2145,Z2145⟩,⟨Z2992,(R Z7401 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4434 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,Z5634,Z1356,Z1356⟩,⟨Z2349,Z6658,Z2349,Z2349⟩,⟨Z3208,Z7693,Z3208,Z3208⟩⟩,⟨⟨Z684,(R (R Z4759 u38 38) u102 102),Z684,Z684⟩,⟨Z1542,(R (R Z5807 u38 38) u102 102),Z1542,Z1542⟩,⟨(R u113 Z2535 113),(R Z6947 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z948,(R (R Z5139 u38 38) u102 102),Z948,Z948⟩,⟨Z1989,(R Z6182 u82 82),Z1989,Z1989⟩,⟨(R u63 Z2821 63),(R (R Z7214 u82 82) u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u86 Z281 86),Z3874,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1181,Z5301,Z1181,Z1181⟩,⟨Z2171,Z6412,Z2171,Z2171⟩,⟨(R u63 Z3037 63),(R Z7503 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z498 76),Z4510,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1412,Z5683,Z1412,Z1412⟩,⟨Z2386,Z6721,Z2386,Z2386⟩,⟨Z3228,Z7755,Z3228,Z3228⟩⟩,⟨⟨Z715,Z4806,Z715,Z715⟩,⟨Z1628,Z5834,Z1628,Z1628⟩,⟨(R u113 Z2573 113),Z7000,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z978,Z5177,Z978,Z978⟩,⟨Z2040,(R Z6218 u82 82),Z2040,Z2040⟩,⟨(R Z2881 u52 52),(R Z7257 u82 82),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u79 Z344 79),Z4018,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1247,Z5460,Z1247,Z1247⟩,⟨(R u44 Z2199 44),Z6518,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u116 Z3099 116),(R Z7542 u88 88),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4608 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,Z5726,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6754 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z745 79),Z4856,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5954,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u100 Z2681 100) 116),(R Z7082 u88 88),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3489⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3762,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1045 u22 22),Z5243,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2119,(R Z6266 u104 104),Z2119,Z2119⟩,⟨(R u113 Z2946 113),(R (R Z7313 u88 88) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4176,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1320 90),Z5506,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2303,Z6563,Z2303,Z2303⟩,⟨(R u127 Z3162 127),Z7582,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4672,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,(R (R Z5791 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2512 49),(R Z6804 u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z766 15),Z4887,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1787 u36 36),Z6054,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2712 49),Z7120,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z5090,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z1894 u38 38),Z6138,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7188 u82 82) u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3843,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1129,(R (R Z5279 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u44 Z2149 44),(R (R Z6374 u88 88) u104 104),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u90 Z3001 90),(R Z7409 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4454,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1369,Z5655,Z1369,Z1369⟩,⟨Z2355,Z6669,Z2355,Z2355⟩,⟨Z3214,Z7704,Z3214,Z3214⟩⟩,⟨⟨Z691,Z4771,Z691,Z691⟩,⟨Z1553,(R (R Z5812 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2540 113),(R Z6957 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z961,Z5146,Z961,Z961⟩,⟨Z2002,(R Z6194 u82 82),Z2002,Z2002⟩,⟨(R u127 Z2837 127),(R Z7225 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3880,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1190,Z5308,Z1190,Z1190⟩,⟨Z2181,Z6428,Z2181,Z2181⟩,⟨(R u127 Z3051 127),(R Z7511 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4522,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1424 90),Z5696,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2395 u102 102),Z6729,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3235 63),Z7839,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z720,Z4811,Z720,Z720⟩,⟨(R Z1653 u88 88),Z5846,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2608 49),(R Z7040 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3697,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z987,Z5189,Z987,Z987⟩,⟨Z2083,(R Z6230 u82 82),Z2083,Z2083⟩,⟨(R Z2885 u52 52),(R (R Z7276 u82 82) u104 104),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z354,Z4038,Z354,Z354⟩,⟨(R u90 Z1262 90),(R (R Z5473 u38 38) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2237 u108 108),Z6539,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3110,(R (R Z7548 u88 88) u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4618 u38 38) u102 102),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1465,Z5735,Z1465,Z1465⟩,⟨(R u44 Z2465 44),Z6767,(R u44 Z2465 44),(R u44 Z2465 44)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z749 79),(R (R Z4870 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5974 u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u116 (R u100 Z2685 100) 116),(R (R Z7088 u88 88) u104 104),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,Z3496⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3773,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u86 Z1052 86),Z5251,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2133,Z6280,Z2133,Z2133⟩,⟨(R u113 Z2955 113),(R Z7319 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4202,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1327 90),Z5591,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2327,Z6568,Z2327,Z2327⟩,⟨(R u127 Z3166 127),Z7596,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4688,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5795 u38 38) u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2520 49),Z6819,(R u49 Z2520 49),(R u49 Z2520 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z787 79),Z4892,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1797 100),Z6078,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2731 113),Z7127,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24316 ok24316)
