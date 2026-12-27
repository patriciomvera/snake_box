import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s35454 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309875) (lf 1044916484390027284) (lf 90117)) (node (lf 6912663591) (lf 864793393975787578) (lf 14093746258) (lf 6912663591)) (node (lf 8634058124478159274122) (lf 7379562416274619760686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408036) (lf 1004403881100640264) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1812045835) (lf 3473755) (lf 108856349114404) (lf 1812045835)) (node (lf 1482805) (lf 1117004870861127756) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 8265060178308352278580) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389332) (lf 1099000916571226162) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 46732801122309) (lf 117660831105059) (lf 9002812839971183280166) (lf 46732801122309)) (node (lf 1116998273120780468) (lf 7084360451406527102992) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 51132995575837) (lf 9150566947541339553850) (lf 51132995575837) (lf 51132995575837)) (node (lf 8255266875) (lf 747672307484622856) (lf 8255266875) (lf 8255266875))) (node (node (lf 10478164982626875818004) (lf 900827139535339566) (lf 882806689282687032) (lf 10478164982626875818004)) (node (lf 125907840344261) (lf 9150395794262824747036) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 9298122893429356281928) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 9932275724) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1204363) (lf 3375425) (lf 6789203541226405904404) (lf 1204363)) (node (lf 7046897701) (lf 918839882200670272) (lf 7046897701) (lf 7046897701)) (node (lf 13758972100) (lf 9150503890549486485550) (lf 13758972100) (lf 13758972100)) (node (lf 16175194343) (lf 1826828) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 3228003) (lf 891813885987192868) (lf 1171471)) (node (lf 12416622771) (lf 123156241842260) (lf 12416622771) (lf 12416622771)) (node (lf 16711950551) (lf 9150566944242804670516) (lf 16711950551) (lf 16711950551)) (node (lf 1135043461982748852) (lf 14966882372) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5838659591) (lf 878307490117713936) (lf 11140956198) (lf 5838659591)) (node (lf 1532085) (lf 864770298930003984) (lf 1532085) (lf 1532085)) (node (lf 1135030266232520908) (lf 8265060184905422045248) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 14020102025499227619436) (lf 7231871349203642138632) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 221199) (lf 1116988376039227438) (lf 8560280143281303289912) (lf 221199)) (node (lf 98531217821735768159698950) (lf 8265006121918684200988) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 1135019264605585484) (lf 16040911047) (lf 16040911047)) (node (lf 3293443) (lf 134148203511820) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 7748515297854340235284) (lf 4630814725)) (node (lf 11745419407) (lf 1080969471201902627) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998050958) (lf 7084369478396991160372) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200723048) (lf 12818137124) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1187857) (lf 3539313) (lf 909835981346619428) (lf 1187857)) (node (lf 135802102669491) (lf 1135024766928781398) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 900819986669961270) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577650871) (lf 884831) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416458901) (lf 810737553593761820) (lf 13288128554) (lf 12416458901)) (node (lf 532543) (lf 927820693713305616) (lf 532543) (lf 532543)) (node (lf 1585320401457348640) (lf 8265105220901695832128) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1056863) (lf 7305739390291907379208) (lf 1056863) (lf 1056863))) (node (node (lf 1564815) (lf 1008905279020367907) (lf 115461874925636) (lf 1564815)) (node (lf 57729259986953) (lf 8265060165114212745244) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161865) (lf 9298239990318203011150) (lf 7584161865) (lf 7584161865)) (node (lf 3178773) (lf 13153894412) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 9003001981259928535060) (lf 11208351879)) (node (lf 32439284441139) (lf 963880284506996808) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970954113218) (lf 8043645206227906461748) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880275) (lf 1004403883113906214) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 3391869) (lf 1044956066809085988) (lf 10134659219)) (node (lf 8120639543) (lf 1135043458626453624) (lf 8120639543) (lf 8120639543)) (node (lf 53332555817037) (lf 7527136375461634375738) (lf 53332555817037) (lf 53332555817037)) (node (lf 141303956283625) (lf 74774038544392) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361555) (lf 981891931620196380) (lf 8560181060790966075442) (lf 10537361555)) (node (lf 2105537) (lf 6641611578635998052380) (lf 2105537) (lf 2105537)) (node (lf 1876131) (lf 7896125307828606435400) (lf 1876131) (lf 1876131)) (node (lf 2023647) (lf 115457848393736) (lf 2023647) (lf 2023647))) (node (node (lf 15101075617) (lf 918834390481076278) (lf 120959567364166) (lf 15101075617)) (node (lf 1044945627757707400) (lf 9150593952646429409308) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8255283307) (lf 1135043453861691476) (lf 8255283307) (lf 8255283307)) (node (lf 3309861) (lf 1098993765584617484) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 6567788569145960087572) (lf 155659)) (node (lf 819750800901554310) (lf 102265520816186) (lf 134155183489116) (lf 819750800901554310)) (node (lf 42336231399437) (lf 8043645202929371578414) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788193594314358860) (lf 9127583752) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13624270987) (lf 3244381) (lf 120952453414948) (lf 13624270987)) (node (lf 29140480991253) (lf 963883583041880142) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672326) (lf 8265069185507607035956) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 112434676543674628493180980) (lf 12348809272) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10182981059645083369476) (lf 878287698908119056) (lf 7748461264554416341030) (lf 10182981059645083369476)) (node (lf 11584834533905444192282) (lf 7896017190651223769104) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 105180088500219139439820828) (lf 7600959383852160712768) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980599003) (lf 882780298319003656) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361557) (lf 95663149137955) (lf 8560181064089500958776) (lf 10537361557)) (node (lf 1026932878649893058) (lf 7527091322972686172188) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6778560549) (lf 9150593976835685220424) (lf 6778560549) (lf 6778560549)) (node (lf 17249018097) (lf 91262015537164) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597587) (lf 3506497) (lf 7748434233061047418900) (lf 1597587)) (node (lf 1333122668064718884) (lf 105558753935395) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 1695823) (lf 9298086850338686091310) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 134153237331980) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301739535) (lf 3178861) (lf 990893079265738788) (lf 5301739535)) (node (lf 16443154611) (lf 131952334995540) (lf 16443154611) (lf 16443154611)) (node (lf 16711950537) (lf 9298167918430513791028) (lf 16711950537) (lf 16711950537)) (node (lf 8121147479) (lf 13288333382) (lf 8121147479) (lf 8121147479))) (node (node (lf 1499287) (lf 927848735286345744) (lf 9003001991155533185062) (lf 1499287)) (node (lf 16980074653) (lf 8855301925681393827856) (lf 16980074653) (lf 16980074653)) (node (lf 1135030266232406172) (lf 927847081992372288) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 14020102025498824900700) (lf 747672312182259720) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1319067) (lf 878301994975412276) (lf 1098979471933669432) (lf 1319067)) (node (lf 127008023060679) (lf 7527172387765978988572) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 8855446073854818779212) (lf 15503777959) (lf 15503777959)) (node (lf 3383707) (lf 1044926379994693644) (lf 3383707) (lf 3383707)))) (node (node (node (lf 107762072748165) (lf 3457353) (lf 108861583835156) (lf 107762072748165)) (node (lf 1071961176664227982) (lf 1116998268757737507) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618231379) (lf 8264961099116549947444) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541480) (lf 122608700391460) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1224988445433233416) (lf 3342709) (lf 1098987168514752548) (lf 1224988445433233416)) (node (lf 135801968418983) (lf 1135026965952036954) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733373595) (lf 9298059833138968330294) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710259515496) (lf 16375513183) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1515669) (lf 837759151358033948) (lf 16375513130) (lf 1515669)) (node (lf 1581247) (lf 981863889644453904) (lf 1581247) (lf 1581247)) (node (lf 17248821469) (lf 8265123235300205346880) (lf 17248821469) (lf 17248821469)) (node (lf 909407) (lf 8560117987306438590472) (lf 909407) (lf 909407))) (node (node (lf 4362346525) (lf 1080962874132037667) (lf 134153572876356) (lf 4362346525)) (node (lf 1477237857281687560) (lf 8265069172313467502620) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 136904835915977) (lf 1080981565829988436) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375389) (lf 107759387836428) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 801731996492808228) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 1135017068199903304) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 9298023803242437673012) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 1044926379995160614) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 3539325) (lf 1099005860212703268) (lf 12013723795)) (node (lf 8120705081) (lf 7600761199080276983824) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605909) (lf 8265006138411358617658) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905641238713) (lf 666607514460258312) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550627475) (lf 1080971123422527516) (lf 127555295051826) (lf 12550627475)) (node (lf 614467) (lf 7527055294175667142684) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 9150503904843137646664) (lf 1892515) (lf 1892515)) (node (lf 9445859000902036996286) (lf 134149546344456) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 352291) (lf 100066497560630) (lf 9002956972751445442630) (lf 352291)) (node (lf 50033081278475) (lf 6862999539014284247086) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449960491) (lf 9150666044325327929434) (lf 7449960491) (lf 7449960491)) (node (lf 3506473) (lf 127550597431308) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 8117315071340380995604) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1008913531397734458) (lf 8560280157574954451026) (lf 8486322024707295297670)) (node (lf 59929625468997) (lf 9298023799943902789678) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211023) (lf 105013292728332) (lf 7584211023) (lf 7584211023))) (node (node (lf 42333143932939) (lf 3408225) (lf 828760191729549348) (lf 42333143932939)) (node (lf 64325255864357) (lf 1080977171206242382) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134471) (lf 981883680853753908) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028069) (lf 1044940129259290680) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12147925139) (lf 810727102260609040) (lf 9002839861568947552294) (lf 12147925139)) (node (lf 16845856947) (lf 9150395787665754980368) (lf 16845856947) (lf 16845856947)) (node (lf 123709890977949) (lf 8265042170506912530496) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846250203) (lf 945830694041714696) (lf 16846250203) (lf 16846250203))) (node (node (lf 14832378013) (lf 963865988708352046) (lf 115461069619256) (lf 14832378013)) (node (lf 1026932878448541828) (lf 7379535384781250838556) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 9298276015816687157320) (lf 1892455) (lf 1892455)) (node (lf 17248821441) (lf 107756703219724) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 7231952420594004721684) (lf 1409359877)) (node (lf 58827831894059) (lf 963877535526600768) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322848423038629232654) (lf 1080959575597416494) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8855513644349823500462) (lf 860288693830090772) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745239183) (lf 3342701) (lf 891820483057057828) (lf 11745239183)) (node (lf 16443154581) (lf 136352529055828) (lf 16443154581) (lf 16443154581)) (node (lf 136354475983048) (lf 8264979114614571089974) (lf 136354475983048) (lf 136354475983048)) (node (lf 16712130803) (lf 1099000918181838922) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 981891930814890000) (lf 11945787434) (lf 14429905047)) (node (lf 1581213) (lf 900799095949033488) (lf 1581213) (lf 1581213)) (node (lf 778327) (lf 8855365002464456196160) (lf 778327) (lf 778327)) (node (lf 141304224719069) (lf 1044909887320309768) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826977) (lf 864790095440904244) (lf 8117459212916736180292) (lf 1826977)) (node (lf 8486466157489772093634) (lf 8265042150715703230492) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584161895) (lf 9298276018015710412876) (lf 7584161895) (lf 7584161895)) (node (lf 3260685) (lf 97863783038988) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 115458653700116) (lf 4764803079)) (node (lf 16174817455) (lf 1135012667535654947) (lf 16174817455) (lf 16174817455)) (node (lf 50033483997203) (lf 8264979113515059462196) (lf 50033483997203) (lf 50033483997203)) (node (lf 7986896979) (lf 778276) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956873) (lf 3424633) (lf 14093533220) (lf 9731956873)) (node (lf 9076653869361651826838) (lf 1117015865977405536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 981884780365381686) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872528070710259417144) (lf 666607512983797768) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1515657) (lf 878307490923020316) (lf 7231952437086679138354) (lf 1515657)) (node (lf 1581121) (lf 1134986279256752144) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 8855446067257749012544) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 7748515291257270468616) (lf 2105583) (lf 2105583))) (node (node (lf 6510092321) (lf 1135006073083625524) (lf 8560280149878373056580) (lf 6510092321)) (node (lf 110514274869385) (lf 1080949679992766492) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803273) (lf 1080983764853276756) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490077) (lf 990902974870536204) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4899086345) (lf 3490133) (lf 909818389160312868) (lf 4899086345)) (node (lf 133602945179827) (lf 112155823800355) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135158341) (lf 8265042163909842763828) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306159669) (lf 122608700391466) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14161436819) (lf 3441023) (lf 11140415526) (lf 14161436819)) (node (lf 136901614297269) (lf 9150287701274697891856) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718605853) (lf 8855337977568157040698) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018041) (lf 7305577260705321746440) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698373275) (lf 810743593928343587) (lf 9003056040948131495986) (lf 14698373275)) (node (lf 1663171) (lf 9297942725255005323292) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 9150512912042392404040) (lf 1990819) (lf 1990819)) (node (lf 8658067553) (lf 990866692060708872) (lf 8658067553) (lf 8658067553))) (node (node (lf 3557072901) (lf 981891933365026870) (lf 13556875338) (lf 3557072901)) (node (lf 120410416455883) (lf 7600869301964008489006) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943819) (lf 9298276029010826690656) (lf 16040943819) (lf 16040943819)) (node (lf 3260715) (lf 81366679322644) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 801722100888190996) (lf 1138823)) (node (lf 3825524745) (lf 900825483422752832) (lf 9003056064037875679324) (lf 3825524745)) (node (lf 12249052438445024641036) (lf 9150485876150976970798) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7449927759) (lf 122607894986764) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887797105876965343236) (lf 3514795) (lf 990889780730806308) (lf 9887797105876965343236)) (node (lf 11363716797751741530148) (lf 1135020368882270286) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14430036119) (lf 1135006070466052148) (lf 14430036119) (lf 14430036119)) (node (lf 9298276040563618513076) (lf 1099000916973879352) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 810733704834072708) (lf 837759150552727568) (lf 8560172046994641551398) (lf 810733704834072708)) (node (lf 12953542837) (lf 837748701165731856) (lf 12953542837) (lf 12953542837)) (node (lf 139103322218701) (lf 7600977398250670227520) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072701) (lf 1098953083654012936) (lf 2072701) (lf 2072701))) (node (node (lf 270359) (lf 1008901984982138926) (lf 134152767569976) (lf 270359)) (node (lf 98531217821735768226848834) (lf 7600923335263932383260) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040927463) (lf 981896874993287244) (lf 16040927463) (lf 16040927463)) (node (lf 3195139) (lf 115454224138252) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 8560117993903508357140) (lf 2483134469)) (node (lf 1433647) (lf 1008911876090232867) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 9150566940944269787182) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242088) (lf 14966489108) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222791) (lf 3441009) (lf 990899676335603748) (lf 11745222791)) (node (lf 93694038668630720082395158) (lf 1008923977362178134) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357961290) (lf 8265006136212335362102) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577880279) (lf 14967079004) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416376969) (lf 1116982327450206224) (lf 1044936275599491114) (lf 12416376969)) (node (lf 2072757) (lf 9150485859658302554128) (lf 2072757) (lf 2072757)) (node (lf 1827031) (lf 1008911876090396736) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975708) (lf 97865662087176) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1826971) (lf 98966985932852) (lf 7748542345840383574084) (lf 1826971)) (node (lf 8486466157489704943750) (lf 7600977378459460927516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121032805) (lf 1117005965339295822) (lf 8121032805) (lf 8121032805)) (node (lf 3440913) (lf 1044936275599491084) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 134150351650836) (lf 9597689991)) (node (lf 1974417) (lf 918844288233209928) (lf 1974417) (lf 1974417)) (node (lf 102158438002440724053245970) (lf 7527136372163099492404) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 127556167467044) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 3539321) (lf 16375513124) (lf 3422724115)) (node (lf 3825655861) (lf 1117024662070427760) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029609626) (lf 8855446061760190873654) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554745) (lf 882780298318807048) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959660571) (lf 927848736091652124) (lf 7305793456577180106802) (lf 3959660571)) (node (lf 1441222253865320480) (lf 9298167898639304491024) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892581) (lf 9298239982621621616704) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 9002893888271801679880) (lf 2056431) (lf 2056431))) (node (node (lf 1319057) (lf 878304194132918326) (lf 9003056050843736145988) (lf 1319057)) (node (lf 15638012101) (lf 9150548916650155622428) (lf 15638012101) (lf 15638012101)) (node (lf 1117020816129425608) (lf 1117015860944044116) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522847) (lf 14764703756) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9731907717) (lf 3490135) (lf 91266713174052) (lf 9731907717)) (node (lf 8929061901273753084066) (lf 1008918477656555596) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51132995510293) (lf 7600977391653600460852) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867061) (lf 1004410480989077554) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46731190509587) (lf 100066497421366) (lf 97867675353126) (lf 46731190509587)) (node (lf 12953526453) (lf 9150368766067990708240) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057741) (lf 981886979388637242) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389615707) (lf 8117233999950018412552) (lf 8389615707) (lf 8389615707))) (node (node (lf 18143888187405) (lf 819750800632234030) (lf 107764488110136) (lf 18143888187405)) (node (lf 97926681115943860034904130) (lf 7527082315773431414812) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852597349) (lf 1117002666804412488) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 81366276538380) (lf 8658034753) (lf 8658034753))) (node (node (lf 3691372583) (lf 1080971125167358006) (lf 990902975944425546) (lf 3691372583)) (node (lf 8634058124478226456770) (lf 9297969756748374245422) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68726792478797) (lf 122604673597448) (lf 68726792478797) (lf 68726792478797)) (node (lf 3440943) (lf 909808493555646484) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155653) (lf 3326259) (lf 81371108507668) (lf 155653)) (node (lf 56628540137479) (lf 900827140340645946) (lf 134154512400466) (lf 56628540137479)) (node (lf 1679437) (lf 7527136368864564609070) (lf 1679437) (lf 1679437)) (node (lf 13429734148749317144652) (lf 1004410478170505224) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 2885787659) (lf 3490139) (lf 111055640805412) (lf 2885787659)) (node (lf 31339638579237) (lf 1135019269370642508) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003847) (lf 8855355988668131672116) (lf 65426781003847) (lf 65426781003847)) (node (lf 112434676557187077582389300) (lf 1004410481391730744) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10182836931262867980292) (lf 119859854393379) (lf 7231952430489609371686) (lf 10182836931262867980292)) (node (lf 1531963) (lf 7379508356586416799760) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 9150593969139103825978) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255135803) (lf 74769609555976) (lf 8255135803) (lf 8255135803))) (node (node (lf 10478164982626875817996) (lf 918829992434565166) (lf 9002893914660080746552) (lf 10478164982626875817996)) (node (lf 112713432342661) (lf 9297969746852769595420) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 8855419050058031251528) (lf 7315693605) (lf 7315693605)) (node (lf 17249050865) (lf 945837291111350284) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335435) (lf 3408193) (lf 7231925398996240449556) (lf 1335435)) (node (lf 7046733833) (lf 918841539252813888) (lf 7046733833) (lf 7046733833)) (node (lf 14765629642) (lf 927837186387722286) (lf 14765629642) (lf 14765629642)) (node (lf 16175194319) (lf 115461539381260) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973579) (lf 3260771) (lf 909828284765110308) (lf 1140973579)) (node (lf 101716973740181) (lf 123151745450051) (lf 101716973740181) (lf 101716973740181)) (node (lf 1843415) (lf 9298140896832749518900) (lf 1843415) (lf 1843415)) (node (lf 2023543) (lf 1004418178778546244) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 900827137522073616) (lf 134151559610406) (lf 5838921751)) (node (lf 16980074677) (lf 7896071233846752313360) (lf 16980074677) (lf 16980074677)) (node (lf 1008927827197264028) (lf 8855355995265201438784) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 14020102025499227619420) (lf 7305658325498614562824) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 188431) (lf 1135002774548742190) (lf 9003002001051137835064) (lf 188431)) (node (lf 118211393167559) (lf 8855301932278463594524) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911015) (lf 8265105227498765598796) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 801731996492808204) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 8117450179329202356244) (lf 10000343173)) (node (lf 16040452263) (lf 1080969474624847936) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998018190) (lf 7379517383576880857140) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395039200706664) (lf 122607492284452) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9346855575561) (lf 3178869) (lf 13288128548) (lf 9346855575561)) (node (lf 101717107859607) (lf 1008926176385433690) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 8265042165009354391606) (lf 138003542139091) (lf 138003542139091)) (node (lf 9150697582724241866934) (lf 1826924) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319061) (lf 878300893853155356) (lf 14093533226) (lf 1319061)) (node (lf 516155) (lf 9150512881256066826256) (lf 516155) (lf 516155)) (node (lf 12987084341976450695200) (lf 8855401031261475225664) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007735) (lf 101164197019656) (lf 1007735) (lf 1007735))) (node (node (lf 8191210140627507527822) (lf 1008905283517022260) (lf 120959433146436) (lf 8191210140627507527822)) (node (lf 57729259970569) (lf 8855355975473992138780) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032777) (lf 9298276019115222040654) (lf 8121032777) (lf 8121032777)) (node (lf 3277077) (lf 945863679390810124) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 9003056024455457079316) (lf 13355835527)) (node (lf 63225878454323) (lf 981894683016511560) (lf 63225878454323) (lf 63225878454323)) (node (lf 981902380672499858) (lf 8265006135112823734324) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880243) (lf 1004410480183771174) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 3416479) (lf 120953527566372) (lf 10403094675)) (node (lf 4362543157) (lf 6641530507245635469328) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057755) (lf 864793388674187322) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018101) (lf 1098953083653816328) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537361547) (lf 1008895937198424092) (lf 9002902918560800620594) (lf 10537361547)) (node (lf 1597507) (lf 6862972507520915324956) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 8043699260418551283784) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 120955406614536) (lf 2023615) (lf 2023615))) (node (node (lf 1335331) (lf 918841538581725238) (lf 127556637229126) (lf 1335331)) (node (lf 1663051) (lf 9298167905236374257692) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 9298167937122211463254) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 1044956066809085964) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548883) (lf 3408183) (lf 7231871355800711905300) (lf 548883)) (node (lf 1035927981531652258) (lf 107214866645050) (lf 15570141288) (lf 1035927981531652258)) (node (lf 59929625469003) (lf 8265006131814288850990) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 14966390792) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3277149) (lf 127550328487972) (lf 13624369291)) (node (lf 64324987412517) (lf 981897981551394894) (lf 64324987412517) (lf 64324987412517)) (node (lf 12617996332616565440534) (lf 8855364995867386429492) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 112434676557187076642734132) (lf 14966784056) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 83418980840616371454885892) (lf 783715955024183312) (lf 8117396146029278461990) (lf 83418980840616371454885892)) (node (lf 11585104751532957909018) (lf 8043591143241168617488) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105181121531399715726917660) (lf 900825484228100160) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16980598971) (lf 891787497707962376) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230805) (lf 95668451049518) (lf 9002902921859335503928) (lf 121506572230805)) (node (lf 918844288368394372) (lf 8264961085922410414108) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443580645) (lf 9298167929425630068808) (lf 16443580645) (lf 16443580645)) (node (lf 17249018081) (lf 2818867212) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 8560090972305744085012) (lf 7158066364012550996100)) (node (lf 1333122666856742920) (lf 105564055699520) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 61028197556295) (lf 963865983540953134) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 105013292859412) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 3244397) (lf 1044936275599491108) (lf 5301985295)) (node (lf 134702322573461) (lf 131948912214083) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843401) (lf 9150666023434607001652) (lf 1843401) (lf 1843401)) (node (lf 8121147447) (lf 14966898758) (lf 8121147447) (lf 8121147447))) (node (node (lf 1761431) (lf 89619862028304) (lf 1044926380263669798) (lf 1761431)) (node (lf 1581237) (lf 9150449830861283524624) (lf 1581237) (lf 1581237)) (node (lf 1826911) (lf 7896134310629814681664) (lf 1826911) (lf 1826911)) (node (lf 139105067245789) (lf 9002758780282980319240) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319063) (lf 837768497676632116) (lf 7453376426261984362564) (lf 1319063)) (node (lf 118210990497927) (lf 7600959364060951412764) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266164902) (lf 9150593979034708475980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211529) (lf 1098969576328445964) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3539273) (lf 8560181044298291658772) (lf 1105927)) (node (lf 1581231) (lf 1116998271643877440) (lf 1581231) (lf 1581231)) (node (lf 63227757764691) (lf 9150404814656219037748) (lf 63227757764691) (lf 63227757764691)) (node (lf 1990771) (lf 122608834625572) (lf 1990771) (lf 1990771))) (node (node (lf 1224996691971784716) (lf 3252619) (lf 13556596772) (lf 1224996691971784716)) (node (lf 7010591510958326464662) (lf 1080987066810892384) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139035) (lf 918834385179476022) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955258445950943288) (lf 16376389748) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416458889) (lf 864776894657355804) (lf 1044950569250865194) (lf 12416458889)) (node (lf 1564859) (lf 1008885487811330064) (lf 1564859) (lf 1564859)) (node (lf 15101304993) (lf 8855419045659984740416) (lf 15101304993) (lf 15101304993)) (node (lf 115457138689183988937637950) (lf 9002839845076273135624) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6509830173) (lf 1080962874132160564) (lf 8117513256112264724548) (lf 6509830173)) (node (lf 1477237857281671176) (lf 963856087936303132) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 136905372803301) (lf 1117010363385823316) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391773) (lf 1098986069003108364) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3293523) (lf 828753594659684388) (lf 1122313)) (node (lf 92487031319405306755432466) (lf 1135017070347386952) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995625029) (lf 7527172400960118521908) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 1098969576328912934) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 3359103) (lf 134148204101668) (lf 14161207443)) (node (lf 11511308769138242404404) (lf 702640712344371216) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 51133398294557) (lf 8855301948771138011194) (lf 51133398294557) (lf 51133398294557)) (node (lf 16712114361) (lf 6567707497755597504520) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698111123) (lf 1116982328255512604) (lf 11946262578) (lf 14698111123)) (node (lf 680003) (lf 783712102706954268) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 9298077857433082495048) (lf 1990891) (lf 1990891)) (node (lf 2105473) (lf 8117513223126915891208) (lf 2105473) (lf 2105473))) (node (node (lf 417827) (lf 107214598209590) (lf 8560280150977884684358) (lf 417827)) (node (lf 99739700883462732043010058) (lf 7084360467899201519662) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255266891) (lf 9298276025712291807322) (lf 8255266891) (lf 8255266891)) (node (lf 3522857) (lf 1099005860212703244) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 8560036929110215540756) (lf 1204357)) (node (lf 3825524773) (lf 1080966176089964602) (lf 9003002015344788996178) (lf 3825524773)) (node (lf 51132458639373) (lf 7527172397661583638574) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 14965571596) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944059559941) (lf 3440993) (lf 882803388063301668) (lf 15944059559941)) (node (lf 64325255864341) (lf 1080977173353726030) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577650899) (lf 1008905279020630068) (lf 16577650899) (lf 16577650899)) (node (lf 139104933028021) (lf 122607895412792) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537312389) (lf 878300893047848976) (lf 7305793449980110340134) (lf 10537312389)) (node (lf 16845856923) (lf 9297969740255699828752) (lf 16845856923) (lf 16845856923)) (node (lf 139103053766861) (lf 8855337980866691924032) (lf 139103053766861) (lf 139103053766861)) (node (lf 16846250171) (lf 990866690986508296) (lf 16846250171) (lf 16846250171))) (node (node (lf 14832345237) (lf 963877534318641198) (lf 120958627840056) (lf 14832345237)) (node (lf 1630279) (lf 8264979100320919928860) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 927853679062138956) (lf 7047274567) (lf 7047274567)) (node (lf 9482761497348356702400) (lf 108856349065228) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 101165002326036) (lf 2483101701)) (node (lf 10994736881380318601250) (lf 981890277923356707) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12322920488879339945998) (lf 1116988373153251374) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 1004403881905946644) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 3285391) (lf 909834881834975268) (lf 13892722831)) (node (lf 1098979476296319124) (lf 138549404860500) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794139) (lf 7379562420672666271798) (lf 1794139) (lf 1794139)) (node (lf 16712130791) (lf 14093639762) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659209) (lf 1008895936393117712) (lf 1098976173398310954) (lf 10134659209)) (node (lf 2072769) (lf 8043681215233716191248) (lf 2072769) (lf 2072769)) (node (lf 778319) (lf 9150512907644345892928) (lf 778319) (lf 778319)) (node (lf 17249050869) (lf 1098953083654062088) (lf 17249050869) (lf 17249050869))) (node (node (lf 1269911) (lf 864790088998453300) (lf 891820485607211076) (lf 1269911)) (node (lf 7896134315035445444742) (lf 8855337961075482624028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121032807) (lf 981897974504915022) (lf 8121032807) (lf 8121032807)) (node (lf 3293453) (lf 882806686598234124) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764852231) (lf 3293515) (lf 120956211920916) (lf 4764852231)) (node (lf 16174669969) (lf 1135012670153392192) (lf 16174669969) (lf 16174669969)) (node (lf 63227757748243) (lf 8855274923874838855732) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896947) (lf 1826852) (lf 7986896947) (lf 7986896947))) (node (node (lf 87970662170760) (lf 3449251) (lf 14764703780) (lf 87970662170760)) (node (lf 9076653868811560468630) (lf 1135030262339436640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 1008906378532257846) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710125199416) (lf 74769206706184) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 828750302433935496) (lf 900827138327379996) (lf 101167015591986) (lf 828750302433935496)) (node (lf 1441187619047669792) (lf 9298122862643030704144) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 942187) (lf 9150593972437638709312) (lf 942187) (lf 942187)) (node (lf 2105567) (lf 8117450172732132589576) (lf 2105567) (lf 2105567))) (node (node (lf 1319069) (lf 1135006070465912884) (lf 990899677409542212) (lf 1319069)) (node (lf 15638012103) (lf 1116978477548601372) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063176) (lf 1117012562409111636) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522845) (lf 111057922768908) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740205138888510980100) (lf 3359063) (lf 11140382756) (lf 9740205138888510980100)) (node (lf 102816619585683) (lf 112163272949836) (lf 102816619585683) (lf 102816619585683)) (node (lf 46734814781461) (lf 8855337974269622157364) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329415253) (lf 1564714) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 1044926379994726438) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 6641611572038928285712) (lf 12953526455) (lf 12953526455)) (node (lf 53332555767885) (lf 9150485882748046737466) (lf 53332555767885) (lf 53332555767885)) (node (lf 16712016057) (lf 7453151213295266594824) (lf 16712016057) (lf 16712016057))) (node (node (lf 8043618171440365453450) (lf 810743601377476654) (lf 1098976173398786098) (lf 8043618171440365453450)) (node (lf 1728707) (lf 6715425576528734748700) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 981894675970031688) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067521) (lf 9003001974662858768392) (lf 8658067521) (lf 8658067521))) (node (node (lf 6778429477) (lf 1008906383028650038) (lf 134153975529546) (lf 6778429477)) (node (lf 113813212455051) (lf 810743596075876398) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250187) (lf 9298276037806919712880) (lf 16846250187) (lf 16846250187)) (node (lf 3309867) (lf 828743699055018004) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 9932455956) (lf 1204359)) (node (lf 7046897703) (lf 900827140743299136) (lf 1098999263142969436) (lf 7046897703)) (node (lf 121509793849541) (lf 9298059828740921819182) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449927727) (lf 107764957872140) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797112474236461066) (lf 3539297) (lf 1044932977064558628) (lf 9887797112474236461066)) (node (lf 11363716797751741530132) (lf 117660831105108) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804116164807) (lf 8265105214304626065460) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863540) (lf 1004413780731969604) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1237015) (lf 864770297587589136) (lf 9002893904764476096550) (lf 1237015)) (node (lf 1581243) (lf 7379562399781945344016) (lf 1581243) (lf 1581243)) (node (lf 123709890863261) (lf 918839882737614912) (lf 123709890863261) (lf 123709890863261)) (node (lf 70926889558125) (lf 747672307753074696) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 270351) (lf 1008913530592428078) (lf 8117513249515194957880) (lf 270351)) (node (lf 98530627489893313900199942) (lf 864776895999770652) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577798375) (lf 1008918473160163404) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 120952453365772) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 9002839851673342902292) (lf 4630618117)) (node (lf 11142112669538808283150) (lf 1008911880586788928) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 131405532717199) (lf 9150593962542034059310) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132323242088) (lf 1004418175557320724) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706439) (lf 3457393) (lf 1044942872669356068) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 1080981571400237142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104575551798932480008470554) (lf 8855301946572114755638) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577880247) (lf 15570108511) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237129) (lf 1134996725959720976) (lf 1098979471933243434) (lf 1237129)) (node (lf 16980025501) (lf 9298059812248247402512) (lf 16980025501) (lf 16980025501)) (node (lf 1827023) (lf 1080969471202066496) (lf 1827023) (lf 1827023)) (node (lf 1056891) (lf 8560090965708674318344) (lf 1056891) (lf 1056891))) (node (node (lf 1237135) (lf 107214463991860) (lf 8117477227315245695044) (lf 1237135)) (node (lf 1646665) (lf 918820091528314908) (lf 1646665) (lf 1646665)) (node (lf 7047258185) (lf 8855446074954330406990) (lf 7047258185) (lf 7047258185)) (node (lf 3457297) (lf 101162317971468) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 8117513229723985657876) (lf 10134560903)) (node (lf 16174817425) (lf 927851487487967304) (lf 16174817425) (lf 16174817425)) (node (lf 102158438020455122562727954) (lf 7600923348458071916596) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 12818677796) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 3187075) (lf 990907372917112868) (lf 5570207763)) (node (lf 66524279136309) (lf 1135039058432458864) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 9150593966940080570422) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130793) (lf 9126903816) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107144219) (lf 89620667334684) (lf 107764085456946) (lf 6107144219)) (node (lf 1581241) (lf 9150666003643397701648) (lf 1581241) (lf 1581241)) (node (lf 1925349) (lf 9298276011418640646208) (lf 1925349) (lf 1925349)) (node (lf 2056415) (lf 108860778528776) (lf 2056415) (lf 2056415))) (node (node (lf 1581217) (lf 864791194952532022) (lf 1098986069003436100) (lf 1581217)) (node (lf 13490495625) (lf 9298122869240100470812) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664621465800) (lf 1135030259721961556) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3178789) (lf 15570108428) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13490004101) (lf 3359067) (lf 1098969576328445988) (lf 13490004101)) (node (lf 8929043885775664726162) (lf 1008918479804039244) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045589) (lf 918833285667848244) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306045013) (lf 11946156082) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 46732801122323) (lf 105564055560256) (lf 8117369124431514189862) (lf 46732801122323)) (node (lf 136902151184565) (lf 9297942718657935556624) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332555702301) (lf 1008908577555513402) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389615675) (lf 8559955857719852957704) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237020685) (lf 878301994572759086) (lf 7748515317645549535288) (lf 51129237020685)) (node (lf 97926681079912863791333380) (lf 810733700471226396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1135017065582329928) (lf 7047258181) (lf 7047258181)) (node (lf 8657969249) (lf 747678904554258444) (lf 8657969249) (lf 8657969249))) (node (node (lf 3154436103) (lf 1116992774085738550) (lf 1098989367538319434) (lf 3154436103)) (node (lf 8043708269824413548682) (lf 7379517380278345973806) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930661) (lf 1004393985495842824) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506479) (lf 9932406804) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 1098959680723779604) (lf 286725)) (node (lf 100617059360903) (lf 918841538850160698) (lf 127558113624156) (lf 100617059360903)) (node (lf 51132458688581) (lf 864786791604420654) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788193594314408012) (lf 1004411577682149384) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 5033271307) (lf 3539291) (lf 344100) (lf 5033271307)) (node (lf 31339638579221) (lf 113260637093966) (lf 31339638579221) (lf 31339638579221)) (node (lf 47834326425623) (lf 9150503893848021368884) (lf 47834326425623) (lf 47834326425623)) (node (lf 112434676557187077582258228) (lf 1004411580903374904) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10182981046450943836164) (lf 138551552344099) (lf 7305739406784581795878) (lf 10182981046450943836164)) (node (lf 32439015923739) (lf 7527082309176361648144) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718491165) (lf 9150666026733141884986) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599027) (lf 801715503818375176) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478164980977407000588) (lf 918841538044854318) (lf 108863999754296) (lf 10478164980977407000588)) (node (lf 125907571875973) (lf 7084369465202851627036) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564549) (lf 9150566955237920948296) (lf 7852564549) (lf 7852564549)) (node (lf 17249050849) (lf 990873288056143884) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597579) (lf 3440961) (lf 7305712375291212873748) (lf 1597579)) (node (lf 7046897673) (lf 927847087293972544) (lf 7046897673) (lf 7046897673)) (node (lf 120960038027460) (lf 8265069182209072152622) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194287) (lf 120959097602060) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973575) (lf 3309923) (lf 12348489764) (lf 1140973575)) (node (lf 134702591025331) (lf 123158389325908) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761481) (lf 8855446060660679245876) (lf 1761481) (lf 1761481)) (node (lf 8121147507) (lf 122608700719172) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237139) (lf 918823943845543952) (lf 9002956955159259398182) (lf 1237139)) (node (lf 1532061) (lf 8043645186436697161744) (lf 1532061) (lf 1532061)) (node (lf 1135030266232520860) (lf 9150503900445091135552) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 14020102025499227553884) (lf 91268592222216) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 778255) (lf 1135014320159031342) (lf 1044936275868319800) (lf 778255)) (node (lf 127007486189767) (lf 9150449837458353291292) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781959) (lf 8265123241897275113548) (lf 16577781959) (lf 16577781959)) (node (lf 3326211) (lf 828753594659684364) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3375433) (lf 8560172037099036901396) (lf 13221568645)) (node (lf 16040452239) (lf 1080969471201927232) (lf 16040452239) (lf 16040452239)) (node (lf 8781650092016033906830) (lf 7527091336166825705524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194345) (lf 105015708942372) (lf 16175194345) (lf 16175194345))) (node (node (lf 18143082815497) (lf 3277173) (lf 1044943972181000228) (lf 18143082815497)) (node (lf 135802102669479) (lf 1080983770423492698) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 8855337975369133785142) (lf 121510733439131) (lf 121510733439131)) (node (lf 2039929) (lf 16375513151) (lf 2039929) (lf 2039929))) (node (node (lf 12416360585) (lf 819744752848519196) (lf 14764703786) (lf 12416360585)) (node (lf 516151) (lf 9298086833846011674640) (lf 516151) (lf 516151)) (node (lf 12987084341976450695200) (lf 9150548936441364922432) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007727) (lf 7748461248061741924360) (lf 1007727) (lf 1007727))) (node (node (lf 1318945) (lf 1008905279020490804) (lf 127556503011396) (lf 1318945)) (node (lf 1477220814650114056) (lf 9150503880653881835548) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 136905372803303) (lf 981902372551442516) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293461) (lf 990899676335603724) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 1098959680724369428) (lf 11208417415)) (node (lf 32439284424723) (lf 1008916280780783688) (lf 32439284424723) (lf 32439284424723)) (node (lf 1089988771729391762) (lf 8855301945472603127860) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315731) (lf 12819152934) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 3441021) (lf 1098999263142838308) (lf 12013707411)) (node (lf 66524816023605) (lf 7084252365015470014480) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555816989) (lf 7896071256936496496698) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956283577) (lf 666607514057605128) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550643867) (lf 1008913529384468508) (lf 115460666966066) (lf 12550643867)) (node (lf 565315) (lf 7084333436405832597532) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 8265060189303468556360) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 127552476479496) (lf 1958111) (lf 1958111))) (node (node (lf 303139) (lf 927841589735833654) (lf 13288439878) (lf 303139)) (node (lf 50033081294923) (lf 9150666010240467468316) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 9298276023513268551766) (lf 7315742763) (lf 7315742763)) (node (lf 3424553) (lf 120953527566348) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 91269397528596) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 963877535123947578) (lf 134155988795496) (lf 1035923583015338118)) (node (lf 51132458688525) (lf 8855301942174068244526) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211051) (lf 1004418174752014344) (lf 7584211051) (lf 7584211051))) (node (node (lf 111061010333835) (lf 3318163) (lf 7248101412) (lf 111061010333835)) (node (lf 64324987412501) (lf 1008919577168183374) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856248672278) (lf 9150512901047276126260) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028083) (lf 945860937456959544) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981059645553156100) (lf 878297594512916496) (lf 8560118003799113007142) (lf 10182981059645553156100)) (node (lf 11585104751532957843482) (lf 8264952072126085890064) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709890977997) (lf 7896107289032050409536) (lf 123709890977997) (lf 123709890977997)) (node (lf 16846315739) (lf 909801896485879816) (lf 16846315739) (lf 16846315739))) (node (node (lf 14832345243) (lf 95663149309998) (lf 909828287046959160) (lf 14832345243)) (node (lf 8412634141899923931268) (lf 9150404801462079504412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 9150666034429723279432) (lf 15638241477) (lf 15638241477)) (node (lf 17249018049) (lf 97859890610188) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1089541) (lf 3547567) (lf 801722104780570644) (lf 1089541)) (node (lf 1333122668064718856) (lf 107215269298240) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 43435743043599) (lf 981880382318870574) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 122605478903828) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 3260781) (lf 101162317971492) (lf 9731956875)) (node (lf 12416622741) (lf 131954482479188) (lf 12416622741) (lf 12416622741)) (node (lf 2040033) (lf 9298239976024551850036) (lf 2040033) (lf 2040033)) (node (lf 7986798647) (lf 13556768842) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 107212048072720) (lf 9003056034351061729318) (lf 12282159251)) (node (lf 12953493661) (lf 9298023783451228373008) (lf 12953493661) (lf 12953493661)) (node (lf 794719) (lf 8043708263219759530048) (lf 794719) (lf 794719)) (node (lf 16980599029) (lf 882780298319052808) (lf 16980599029) (lf 16980599029))) (node (node (lf 1319055) (lf 878304193998700596) (lf 108864805060676) (lf 1319055)) (node (lf 127008023109831) (lf 900805693018800156) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 9298167931624653324364) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 828760191729549324) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543577607) (lf 3162443) (lf 9002902902068126203924) (lf 1543577607)) (node (lf 1433745) (lf 1116998268757762112) (lf 1433745) (lf 1433745)) (node (lf 47834460741651) (lf 7084387492795500675124) (lf 47834460741651) (lf 47834460741651)) (node (lf 7852679251) (lf 516132) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224996691971784712) (lf 3375481) (lf 1044946171204288548) (lf 1224996691971784712)) (node (lf 9076653869361651925158) (lf 1080987068958376032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 8265060179407863906358) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259515448) (lf 1099000918718709842) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1319049) (lf 864780749122306076) (lf 1098999263142838314) (lf 1319049)) (node (lf 1564855) (lf 1080943082922999824) (lf 1564855) (lf 1564855)) (node (lf 1153045214564941984) (lf 9150566950839874437184) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105595) (lf 7305793433487435923464) (lf 2105595) (lf 2105595))) (node (node (lf 4362346513) (lf 1080971125033140276) (lf 8560235113882099269700) (lf 4362346513)) (node (lf 13490512069) (lf 981870486714220572) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388489) (lf 1135024762163740756) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440925) (lf 13288128524) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1140924423) (lf 3342675) (lf 882796790993436708) (lf 1140924423)) (node (lf 102816619602099) (lf 927853684363739212) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672045651) (lf 900818887158333492) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867123) (lf 1099000915765919782) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013756563) (lf 3383707) (lf 801731996492840998) (lf 12013756563)) (node (lf 106115288719541) (lf 8264843985735028801552) (lf 106115288719541) (lf 106115288719541)) (node (lf 68725718605901) (lf 9150449853951027707962) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249018089) (lf 6789068426640514777096) (lf 17249018089) (lf 17249018089))) (node (node (lf 12550627467) (lf 1134996726765027356) (lf 134152364916786) (lf 12550627467)) (node (lf 1614019) (lf 8264925057125391384604) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 927851480038883400) (lf 1925283) (lf 1925283)) (node (lf 8658067577) (lf 9002956938666584981512) (lf 8658067577) (lf 8658067577))) (node (node (lf 1368227) (lf 963877534855512118) (lf 115462277578826) (lf 1368227)) (node (lf 99740291179273090748661770) (lf 7379508373079091216430) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255266859) (lf 9150666047623862812768) (lf 8255266859) (lf 8255266859)) (node (lf 3162411) (lf 134148204101644) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 747678909252026388) (lf 1335429)) (node (lf 2617548809) (lf 1135014320964337722) (lf 9003056058540317540434) (lf 2617548809)) (node (lf 59928551661581) (lf 900815588623450158) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960527) (lf 105015306240012) (lf 7449960527) (lf 7449960527))) (node (node (lf 42333143965709) (lf 3473761) (lf 891810587452260388) (lf 42333143965709)) (node (lf 64324987297813) (lf 1117005968225271886) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134423) (lf 1080962874132299828) (lf 14430134423) (lf 14430134423)) (node (lf 136905641205941) (lf 1098979471933300792) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12147990677) (lf 819744752043212816) (lf 107763280150566) (lf 12147990677)) (node (lf 138001260109979) (lf 9297978747454954586128) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733389981) (lf 9150485886046581620800) (lf 121510733389981) (lf 121510733389981)) (node (lf 16846119099) (lf 1044909887320260616) (lf 16846119099) (lf 16846119099))) (node (node (lf 990879889489084564) (lf 981880387217866798) (lf 127555697705016) (lf 990879889489084564)) (node (lf 47834058006599) (lf 7379562406379015110684) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274535) (lf 8265069198701746569292) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 111055640756236) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 7748461254658811691028) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 981890277923381312) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12322920488879339913230) (lf 1135002771931168814) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856946281) (lf 12819005460) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 3375473) (lf 13153894436) (lf 11745222795)) (node (lf 1499191) (lf 138551552344148) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 7527136373262611120182) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130775) (lf 14966997074) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416376981) (lf 1008913528579162128) (lf 882806686598234154) (lf 12416376981)) (node (lf 16980123805) (lf 8265042144118633463824) (lf 16980123805) (lf 16980123805)) (node (lf 1843423) (lf 9298086860234290741312) (lf 1843423) (lf 1843423)) (node (lf 17249050845) (lf 7231925392399170682888) (lf 17249050845) (lf 17249050845))) (node (node (lf 1269903) (lf 900827139937992756) (lf 9002902928456405270596) (lf 1269903)) (node (lf 8486430125394151096454) (lf 9150485866255372320796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 1008919572671791182) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326221) (lf 909828284765110284) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764917767) (lf 3342667) (lf 127553281785876) (lf 4764917767)) (node (lf 1581201) (lf 1135012667535679552) (lf 1581201) (lf 1581201)) (node (lf 102158438020456222141603906) (lf 9150422829054728552500) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255332435) (lf 122609640030244) (lf 8255332435) (lf 8255332435))) (node (node (lf 1204243) (lf 3473785) (lf 15570108452) (lf 1204243)) (node (lf 1515577) (lf 1135030264486920288) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 1116992771199762486) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554793) (lf 747672307484426248) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269787) (lf 918841536836894748) (lf 8117396152626348228658) (lf 1269787)) (node (lf 1441222253865320504) (lf 8855446040869469945872) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 942115) (lf 9298167925027583557696) (lf 942115) (lf 942115)) (node (lf 2105535) (lf 8560172030501967134728) (lf 2105535) (lf 2105535))) (node (node (lf 10805813393) (lf 1135014320561684532) (lf 9003002007648207601732) (lf 10805813393)) (node (lf 13490512009) (lf 1134992876326518812) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664621465828) (lf 1135026961187029076) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359007) (lf 1098989367538040844) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9731907719) (lf 3408215) (lf 990883183660941348) (lf 9731907719)) (node (lf 133603213598867) (lf 963882483530252364) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158293) (lf 9150485879449511854132) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867109) (lf 778282) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1220629) (lf 3506559) (lf 1098969576328478758) (lf 1220629)) (node (lf 136902151184567) (lf 7084333429808762830864) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057749) (lf 9298059835337991585850) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445854497302812360888) (lf 81372987424776) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1286173) (lf 810743594935025710) (lf 7305793459875714990136) (lf 1286173)) (node (lf 1613893) (lf 7084360458003596869660) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1008916274136907848) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 1044909887589253128) (lf 8658034801) (lf 8658034801))) (node (node (lf 10773348927598900822020) (lf 1008913531129298998) (lf 8117513259410799607882) (lf 10773348927598900822020)) (node (lf 120410282221707) (lf 8264952088618760306734) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930667) (lf 122607895044152) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326251) (lf 882786895388770324) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1044916484390076436) (lf 1335431)) (node (lf 7046750217) (lf 918839882200645667) (lf 1099005860212736104) (lf 7046750217)) (node (lf 120960038027460) (lf 918829987132964910) (lf 120960038027460) (lf 120960038027460)) (node (lf 7449731119) (lf 122608700391436) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887797112474035109892) (lf 3162467) (lf 97863783039012) (lf 9887797112474035109892)) (node (lf 11363716796102272647188) (lf 119859854393428) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9076798001593970114710) (lf 9150548929844295155764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1117027414004498612) (lf 13154902084) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5838659603) (lf 864780748316999696) (lf 8560181054193896308774) (lf 5838659603)) (node (lf 12953542813) (lf 7527136352371890192400) (lf 12953542813) (lf 12953542813)) (node (lf 139103322218653) (lf 7896125303430559924288) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329366109) (lf 6567788562548890320904) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778273) (lf 1080959579020197934) (lf 8560235107285029503032) (lf 778273)) (node (lf 98531217785703672605851654) (lf 7896071240443822080028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 1080976068271833164) (lf 15638257863) (lf 15638257863)) (node (lf 3227907) (lf 127550328438796) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 7305793440084505690132) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 1008911876090257472) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998051014) (lf 9150666020136072118318) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657386792662171752) (lf 1099000914557960212) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892968591) (lf 3482023) (lf 107759387836452) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 1117010366271782998) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 9150449851752004452406) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781975) (lf 15571083368) (lf 16577781975) (lf 16577781975))) (node (node (lf 1515671) (lf 783715955829489692) (lf 13153894442) (lf 1515671)) (node (lf 2072733) (lf 918813494458548240) (lf 2072733) (lf 2072733)) (node (lf 1843297) (lf 1116998268757901376) (lf 1843297) (lf 1843297)) (node (lf 1056887) (lf 9002812823478508863496) (lf 1056887) (lf 1056887))) (node (node (lf 1564823) (lf 963869287243235380) (lf 909834884116725828) (lf 1564823)) (node (lf 57729259987013) (lf 7896125283639350624284) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 9150593980134220103758) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490065) (lf 1098979471933243404) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 8560235087493820203028) (lf 11208302727)) (node (lf 131954281660560) (lf 109956800512035) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438020456222074355730) (lf 864790090139303988) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662547) (lf 134153237332004) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570256915) (lf 3219847) (lf 115455969345572) (lf 5570256915)) (node (lf 4362543159) (lf 1135039060579942512) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 9150666024534118629430) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 990866690986311688) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107127827) (lf 107212853379100) (lf 8560172053591711318066) (lf 6107127827)) (node (lf 17248559289) (lf 9298239956233342550032) (lf 17248559289) (lf 17248559289)) (node (lf 1990885) (lf 7600977402648716738632) (lf 1990885) (lf 1990885)) (node (lf 2056383) (lf 111059801817096) (lf 2056383) (lf 2056383))) (node (node (lf 1843361) (lf 900819991971561526) (lf 111063962566726) (lf 1843361)) (node (lf 128106595131529) (lf 8265123215508996046876) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621449416) (lf 1117024657037197396) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3227941) (lf 884748) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13490069641) (lf 3391835) (lf 97859890659364) (lf 13490069641)) (node (lf 8929061900174174208146) (lf 1080976071694614604) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327135043605) (lf 7896125296833490157620) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305913909) (lf 14966734898) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46731190509573) (lf 13086916643) (lf 8560090982201348735014) (lf 46731190509573)) (node (lf 16711622837) (lf 6715425569931664982032) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057693) (lf 1080966172667183162) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255332443) (lf 666607518889443336) (lf 8255332443) (lf 8255332443))) (node (node (lf 10477894764999764770828) (lf 837765199141748782) (lf 8117450199120411656248) (lf 10477894764999764770828)) (node (lf 97926681115941660810297348) (lf 8264952078723155656732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 8855401035659521736776) (lf 7047258149) (lf 7047258149)) (node (lf 8657969217) (lf 801722100888010764) (lf 8657969217) (lf 8657969217))) (node (node (lf 6912598055) (lf 1135007172595253302) (lf 120960372670546) (lf 6912598055)) (node (lf 8634004080183119200394) (lf 819750795330633774) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129722662989) (lf 1004400582565707784) (lf 62129722662989) (lf 62129722662989)) (node (lf 3162419) (lf 945837291111481364) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90119) (lf 3424565) (lf 747678904822841364) (lf 90119)) (node (lf 127005875364007) (lf 927848738104918074) (lf 14764834908) (lf 127005875364007)) (node (lf 59928551710789) (lf 7896071250339426730030) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845590604) (lf 12818907144) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5033517067) (lf 3178845) (lf 115454224187428) (lf 5033517067)) (node (lf 64325255864371) (lf 113262784577614) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003799) (lf 9298077846437966217268) (lf 65426781003799) (lf 65426781003799)) (node (lf 112434528969722038816768052) (lf 12819300408) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10182981059645553156114) (lf 734172510832263184) (lf 101166210285606) (lf 10182981059645553156114)) (node (lf 67623924949035) (lf 810727103401459728) (lf 67623924949035) (lf 67623924949035)) (node (lf 105181121531399715726983244) (lf 7527172407557188288576) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980599019) (lf 828737101985251336) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164982626875768844) (lf 927848737299611694) (lf 8117459206319666413624) (lf 10478164982626875768844)) (node (lf 125907840311429) (lf 7379517370382741323804) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564517) (lf 8855446071655795523656) (lf 7852564517) (lf 7852564517)) (node (lf 17249050817) (lf 1098959680723648524) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335443) (lf 3473729) (lf 97866467393556) (lf 1335443)) (node (lf 1333096278577676296) (lf 927848738507571264) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 14765629636) (lf 9150512897748741242926) (lf 14765629636) (lf 14765629636)) (node (lf 16040943823) (lf 14966161420) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154255887) (lf 3342691) (lf 945857082320945188) (lf 3154255887)) (node (lf 12148170901) (lf 131948912214051) (lf 12148170901) (lf 12148170901)) (node (lf 2040023) (lf 9150593965840568942644) (lf 2040023) (lf 2040023)) (node (lf 8121147495) (lf 1099000917779185732) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237127) (lf 918841536031588368) (lf 8560280133385698639910) (lf 1237127)) (node (lf 2072763) (lf 8265006115321614434320) (lf 2072763) (lf 2072763)) (node (lf 1135028616763637916) (lf 9298077853035035983936) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 14020088513050675347548) (lf 8560036922513145774088) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 86441664369572614215221262) (lf 819754099167117364) (lf 9003056044246666379320) (lf 86441664369572614215221262)) (node (lf 113812943986823) (lf 9298023790048298139676) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781927) (lf 9298140910026889052236) (lf 16577781927) (lf 16577781927)) (node (lf 3482023) (lf 11140382732) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 3424585) (lf 9002893894868871446548) (lf 13221666949)) (node (lf 131403384938639) (lf 1080971125838446656) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 819754093865517108) (lf 1728595) (lf 1728595)) (node (lf 17248952553) (lf 122607894986788) (lf 17248952553) (lf 17248952553))) (node (node (lf 10035172900632860393480) (lf 3309941) (lf 108858899480612) (lf 10035172900632860393480)) (node (lf 100617327796375) (lf 1117012562409111619) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139083) (lf 9150485880549023481910) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528306077753) (lf 16376127604) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1220745) (lf 878301993364799516) (lf 15570108458) (lf 1220745)) (node (lf 516143) (lf 963849490866536464) (lf 516143) (lf 516143)) (node (lf 1585337444088922144) (lf 9298122889031309770816) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 974959) (lf 8117396129536604045320) (lf 974959) (lf 974959))) (node (node (lf 2214830097) (lf 1008913530995081268) (lf 13154222148) (lf 2214830097)) (node (lf 12101532526851584983048) (lf 9298077833243826683932) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 132506789404873) (lf 1008923970718318676) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326229) (lf 1044942872669356044) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3227987) (lf 91262283989028) (lf 13355901063)) (node (lf 63225878470707) (lf 1080973874818842696) (lf 63225878470707) (lf 63225878470707)) (node (lf 1089990970752647314) (lf 9150449850652492824628) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315699) (lf 14966636582) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 3506557) (lf 127550597431332) (lf 14161191059)) (node (lf 8120639541) (lf 7526974222785304559632) (lf 8120639541) (lf 8120639541)) (node (lf 51133398294605) (lf 8043645209526441345082) (lf 51133398294605) (lf 51133398294605)) (node (lf 16712114409) (lf 6124985639985762959368) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698127515) (lf 1080953531236483100) (lf 120958225186866) (lf 14698127515)) (node (lf 581699) (lf 7379481341585722294300) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 8855355999663247949896) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 9127690248) (lf 1958079) (lf 1958079))) (node (node (lf 319523) (lf 927848737836482614) (lf 134153707094086) (lf 319523)) (node (lf 58829979639883) (lf 9298275991627431346204) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960523) (lf 9298167939321234718810) (lf 7449960523) (lf 7449960523)) (node (lf 3457321) (lf 1098999263142838284) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 7748380189865518874644) (lf 1106053)) (node (lf 1035927981061849222) (lf 1008908582051905594) (lf 16375513196) (lf 1035927981061849222)) (node (lf 59928551710733) (lf 9150449847353957941294) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211047) (lf 1099000913752653832) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559947) (lf 3375457) (lf 134148203560996) (lf 15944059559947)) (node (lf 31339638464533) (lf 1008919579315667022) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248573974) (lf 963869282075836468) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641320629) (lf 1004418177973239864) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10537312403) (lf 810737552788455440) (lf 828753598149492774) (lf 10537312403)) (node (lf 12550824091) (lf 8855247882485865283600) (lf 12550824091) (lf 12550824091)) (node (lf 139103322218715) (lf 8043681241621995257920) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846315707) (lf 9127100424) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805813397) (lf 107214061338670) (lf 9002920936257845018680) (lf 10805813397)) (node (lf 1026930679425286276) (lf 7084387479601361141788) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 9298239987019668127816) (lf 16443547845) (lf 16443547845)) (node (lf 17248952545) (lf 101158828146700) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 872488965) (lf 3178821) (lf 9002812830075578630164) (lf 872488965)) (node (lf 32438747488267) (lf 963875879145439267) (lf 32438747488267) (lf 32438747488267)) (node (lf 61028197556239) (lf 1008901980485746734) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040714415) (lf 1004400583371014164) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 3309933) (lf 1098979471933243428) (lf 9731956871)) (node (lf 16443187381) (lf 136350381572180) (lf 16443187381) (lf 16443187381)) (node (lf 2040009) (lf 9298276004821570879540) (lf 2040009) (lf 2040009)) (node (lf 7986667575) (lf 14966931530) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 963877532305375248) (lf 1098969576329019430) (lf 12282159239)) (node (lf 16980123829) (lf 7527172381168909221904) (lf 16980123829) (lf 16980123829)) (node (lf 778331) (lf 8265069192104676802624) (lf 778331) (lf 778331)) (node (lf 16980599005) (lf 9127149576) (lf 16980599005) (lf 16980599005))) (node (node (lf 1564833) (lf 864790088797028387) (lf 7748524331441874059332) (lf 1564833)) (node (lf 127007486173319) (lf 8043681221830785957916) (lf 127007486173319) (lf 127007486173319)) (node (lf 66528037642343) (lf 9150666036628746534988) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244301) (lf 11945787404) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 111060607123476) (lf 2617319431)) (node (lf 1974447) (lf 1116999922857476160) (lf 1974447) (lf 1974447)) (node (lf 63228026200147) (lf 7527109350565335220276) (lf 63228026200147) (lf 63228026200147)) (node (lf 7852679219) (lf 1564708) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971768328) (lf 3408249) (lf 111057922768932) (lf 1224996691971768328)) (node (lf 9076653869361651925142) (lf 1117015863829921888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 9150503894947532996662) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872496543863466164280) (lf 134155384815724) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1515681) (lf 864776894858919964) (lf 1099005860212703274) (lf 1515681)) (node (lf 1564847) (lf 1116971880478834704) (lf 1564847) (lf 1564847)) (node (lf 876645) (lf 9298140903429819285568) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 107761266884616) (lf 2105591) (lf 2105591))) (node (node (lf 6509830161) (lf 1135006070465789987) (lf 9002956971651933814852) (lf 6509830161)) (node (lf 128106595147973) (lf 1008892084881096732) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 1008926169741606996) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473693) (lf 13556596748) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1140924421) (lf 3391829) (lf 891803990382395428) (lf 1140924421)) (node (lf 100617462112403) (lf 927853686511222860) (lf 100617462112403) (lf 100617462112403)) (node (lf 51132995624981) (lf 8043681235024925491252) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306159701) (lf 122607894986794) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14161240211) (lf 3408255) (lf 828753594659717158) (lf 14161240211)) (node (lf 12416639157) (lf 8855139796094808195088) (lf 12416639157) (lf 12416639157)) (node (lf 51133398229021) (lf 8265042167208377647162) (lf 51133398229021) (lf 51133398229021)) (node (lf 141303956185273) (lf 7231790284410349322248) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698111115) (lf 1135014318951071772) (lf 9002956961756329164850) (lf 14698111115)) (node (lf 1630403) (lf 9150368772665060474908) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 8855365006862502707272) (lf 1990851) (lf 1990851)) (node (lf 8658067569) (lf 8560280116893024223240) (lf 8658067569) (lf 8658067569))) (node (node (lf 1466531) (lf 981884785264377910) (lf 127556905664586) (lf 1466531)) (node (lf 99740291233316286277107722) (lf 7527082325669036064814) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7181262891) (lf 9298240000213807661152) (lf 7181262891) (lf 7181262891)) (node (lf 3244331) (lf 747678904554389524) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 9002758786880050085908) (lf 1597573)) (node (lf 7046750245) (lf 900825483422728227) (lf 1044956067077619804) (lf 7046750245)) (node (lf 59929625468941) (lf 8265042160611307880494) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449960495) (lf 105015708942348) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887580933094851559428) (lf 3490145) (lf 11945787428) (lf 9887580933094851559428)) (node (lf 11363446580124630417428) (lf 1135020366734786638) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 16577650887) (lf 1116991671688134708) (lf 16577650887) (lf 16577650887)) (node (lf 1135043461982863588) (lf 1098983324787834936) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12147925125) (lf 878301992559493136) (lf 7748515307749944885286) (lf 12147925125)) (node (lf 1126004372998078618) (lf 7084387473004291375120) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053766813) (lf 9298059838636526469184) (lf 139103053766813) (lf 139103053766813)) (node (lf 9298289549712696230074) (lf 74774038741000) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270363) (lf 981891932828155950) (lf 12348915768) (lf 270363)) (node (lf 56630687948871) (lf 7527136358968959959068) (lf 56630687948871) (lf 56630687948871)) (node (lf 6912794663) (lf 963882476215369804) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 294924) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 8117396136133673811988) (lf 1409392645)) (node (lf 10994736881380117200906) (lf 981891934036115520) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717255) (lf 9298122879135705120814) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084186217) (lf 9932890132) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892706443) (lf 3408241) (lf 945863679390810148) (lf 13892706443)) (node (lf 31339772796967) (lf 981902379597906006) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694859) (lf 864791189650931766) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130743) (lf 14764728412) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237141) (lf 1080953530431176720) (lf 12348489770) (lf 1237141)) (node (lf 1482909) (lf 8855337954478412857360) (lf 1482909) (lf 1482909)) (node (lf 1827035) (lf 981890277923520576) (lf 1827035) (lf 1827035)) (node (lf 16980549853) (lf 7305712368694143107080) (lf 16980549853) (lf 16980549853))) (node (node (lf 1564827) (lf 918841538447507508) (lf 111063828348996) (lf 1564827)) (node (lf 8486466154191170060422) (lf 9298059818845317169180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161893) (lf 1080977167783460942) (lf 7584161893) (lf 7584161893)) (node (lf 3375377) (lf 12348489740) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4765048839) (lf 3391821) (lf 9932996628) (lf 4765048839)) (node (lf 1974465) (lf 1135014321366990912) (lf 1974465) (lf 1974465)) (node (lf 102157552558725185994768402) (lf 7379562419573154644020) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7718199347) (lf 122610311200804) (lf 7718199347) (lf 7718199347))) (node (node (lf 1543675923) (lf 3506553) (lf 884772) (lf 1543675923)) (node (lf 35737953558581) (lf 1117024659922944112) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675162) (lf 1135007169977679926) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130805) (lf 828737101985054728) (lf 16712130805) (lf 16712130805))) (node (node (lf 1946378259) (lf 927831143905607708) (lf 8560118010396182773810) (lf 1946378259)) (node (lf 11806492703664705568800) (lf 9150593946049359642640) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 106994141370981130044981282) (lf 9150666030031676768320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 882780301003620360) (lf 2056439) (lf 2056439))) (node (node (lf 15100813469) (lf 837769597188259894) (lf 1044942872938086468) (lf 15100813469)) (node (lf 128106595147913) (lf 8265105201110486532124) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 1080987063388209236) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490079) (lf 14093533196) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13490004103) (lf 3424599) (lf 1044926379994693668) (lf 13490004103)) (node (lf 6863008549520194945170) (lf 981896882039767116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327672045637) (lf 9298059832039456702516) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867093) (lf 1004403883919212594) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29139004465171) (lf 95668450910254) (lf 6789203551122010554406) (lf 29139004465171)) (node (lf 16711622839) (lf 783705505637187600) (lf 16711622839) (lf 16711622839)) (node (lf 53332555767837) (lf 918836584202731578) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 7748299118475156291592) (lf 2056315) (lf 2056315))) (node (node (lf 15944730714125) (lf 878300895061114926) (lf 7453367412465659838520) (lf 15944730714125)) (node (lf 46734412161093) (lf 7379508363183486566428) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 1080973869248577608) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 9003056017858387312648) (lf 8658034785) (lf 8658034785))) (node (node (lf 1368103) (lf 1080963977066709046) (lf 9002956974950468698186) (lf 1368103)) (node (lf 129207314800843) (lf 9150395804158429397038) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722712141) (lf 105012487553032) (lf 62129722712141) (lf 62129722712141)) (node (lf 3359023) (lf 891794094777729044) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1098959680723828756) (lf 1597575)) (node (lf 3825508361) (lf 918839888039215168) (lf 3825508361) (lf 3825508361)) (node (lf 120960038027460) (lf 8265060175009817395246) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194347) (lf 778252) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887797112474236461060) (lf 3195235) (lf 882806686598234148) (lf 9887797112474236461060)) (node (lf 11363716797751741415444) (lf 123151745450019) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 15101255881) (lf 8265123228703135580212) (lf 15101255881) (lf 15101255881)) (node (lf 1135041812513980596) (lf 13154115652) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3691175943) (lf 864770297789153296) (lf 127554489745446) (lf 3691175943)) (node (lf 16980123835) (lf 7600923328666862616592) (lf 16980123835) (lf 16980123835)) (node (lf 139103053652125) (lf 8043699256020504772672) (lf 139103053652125) (lf 139103053652125)) (node (lf 114852675792889672658419804) (lf 6789149491433807593480) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 221207) (lf 1080971124630487086) (lf 9002956965054864048184) (lf 221207)) (node (lf 98531217821732469624815622) (lf 8043645193033766928412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 1117004865827668044) (lf 15638257831) (lf 15638257831)) (node (lf 3285391) (lf 7248052236) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 107762072190996) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 1008913531800387648) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 999912930287337614) (lf 9298276001523035996206) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657395039200723052) (lf 122606686879780) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 7600842263877932630150) (lf 3506545) (lf 1098986069003108388) (lf 7600842263877932630150)) (node (lf 101717107957927) (lf 1135024764781297750) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 7527172402059630149686) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781943) (lf 1564780) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805747849) (lf 878297595318222876) (lf 1044942872669356074) (lf 10805747849)) (node (lf 1135012671697354908) (lf 8265060158517142978576) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1585337444088922204) (lf 1135012667535818816) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1056879) (lf 7231952413996934955016) (lf 1056879) (lf 1056879))) (node (node (lf 1826967) (lf 963877534721294388) (lf 9002920942854914785348) (lf 1826967)) (node (lf 40136939708425) (lf 8043699236229295472668) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121098345) (lf 9150666037728258162766) (lf 8121098345) (lf 8121098345)) (node (lf 3522833) (lf 909834881834975244) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 9002956945263654748180) (lf 13355786375)) (node (lf 1466419) (lf 109964249694280) (lf 1466419) (lf 1466419)) (node (lf 133605361344659) (lf 7896071253637961613364) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662515) (lf 134155384815652) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570453523) (lf 3375485) (lf 1098993765584617508) (lf 5570453523)) (node (lf 66524816023607) (lf 1135043456478969976) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817045) (lf 7379562422871689527354) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712130745) (lf 1044909887320064008) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107389979) (lf 963877533110681628) (lf 9002893911361545863218) (lf 6107389979)) (node (lf 1581217) (lf 9298275985030361579536) (lf 1581217) (lf 1581217)) (node (lf 1876163) (lf 918844280784126024) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 909801898767892488) (lf 2023663) (lf 2023663))) (node (node (lf 15100813457) (lf 900827140072210486) (lf 115462009143366) (lf 15100813457)) (node (lf 15638012041) (lf 9298140883638609985564) (lf 15638012041) (lf 15638012041)) (node (lf 1925227) (lf 1135039055815114836) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 16375513100) (lf 3260709) (lf 3260709)))) (node (node (node (lf 900799099506311300) (lf 3440987) (lf 101158828195876) (lf 900799099506311300)) (node (lf 8929061901273685835922) (lf 1080976073842098252) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12544308438262509879316) (lf 8043699249423435006004) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329169461) (lf 1004418177570586674) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 10939433027) (lf 801732000385220646) (lf 46732801187861)) (node (lf 16711688377) (lf 6862999522521609830416) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556749) (lf 1135009369000935482) (lf 68725718556749) (lf 68725718556749)) (node (lf 8255332411) (lf 9002677715489687502856) (lf 8255332411) (lf 8255332411))) (node (node (lf 85837127537679366701088780) (lf 864786796906020910) (lf 8560172056890246201400) (lf 85837127537679366701088780)) (node (lf 97926681115943859833552900) (lf 8855247889082935050268) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 9150548940839411433544) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 882786895388639244) (lf 8657838145) (lf 8657838145))) (node (node (lf 3691307015) (lf 1135014320695902262) (lf 127557442535506) (lf 3691307015)) (node (lf 8634058123378647646346) (lf 837765193840148526) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930637) (lf 860288693024784392) (lf 68727060930637) (lf 68727060930637)) (node (lf 3277107) (lf 990873288056274964) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p35454 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x329c27a932aa6bf06240e1535d807e0df27b9cf7306f94d6e06d9310a6b3162c2ea93578aca1a623f2c8d30fc921e644c8878901b234c40653558956325c9a08ca6a6a71a1c9a8c37d269f20dc463512581b24c42807d00f22494d363e288c6a697018405c820ca693169c2cf86f4848f1da412381c2a68f01a42d483b88e0b07bc385870504fd02e605c80b500550df61b2837ca68b159c00f820ca6870d3435b8129059d445e296877f0a8511961b98464a01f4d0c807847d222d4d0e23a847120154d0627b932aa67f072499ec1590301472e23a91caa67711f423a91cca67305bc05681c2a66b1ddc2989329089221ec43e88ed11c6223c43a93350a854cde0ac85312652112443d887d11da238c3e4887503024cd60cc848ca6671ddc998c4f726364cbe0e5932d913606043e9c82d0fa54cae0e8930ca653057c381844909794c9e0ec81528a8f14b42a3438f808a0e3a992c5390a6a12c2991c59f0bb14c86310861f0ae54c7e1a6812905954c7644988d191a6234298dc52d039613dc2a153199a76350c2248d4aa62f167c2ea4fd5880e10547ea53158ffa20ba8ead06123aa11cc90953138e9e1d5c39c531186ca00fc0848f7306f911963348464a24b405c892847322354c3e71e8ecd08e63a9a232c0f108c94c36296877f0a864a741ac44bb82b6112425d530b835206cc0a95309894a1182983c5e50106155c11a88a70feb207c3fa530581ce119a981c05d041d4c0629b853908c14bfe2d385a30ed109a60f58268a5fb074c0a952fb86e6039c23252f986e6119296fc12905a1493e0f6859f04153f9605383450c261dec95286410fef493c3fb4fd3814e08fa7e8c76d0cf21c8a314c62d0c5215ca7e4c1e9010608da7dfccab19424b7c65744059f7e10147e284071fc910167df8fd1080a3f227e8c40b1f7f3f4c7e884111f7d4bde92687aca5eb1dbc39151d3881a10248e952f380764bba978c1e9010e08da977c58106fd4bb620a85810bca0d940f48083007608dc3f6837e906f223441b52eb81b600f414a847524d6499693281088f8b22343e252e98c8e19143b452e78e6e1a6a7b9c8390f8f207c3e34f6b9ed63dcc2388f529dc310442098ee0a5cb158c2b287168f5316a43d452e381fe0602220c53501661102970c7910a994b7e3b786f90bfe13b4392863f11c2238c45b52dd8ee60d5a96dc52d0ef6151296cc5830bca07a404181f5046a49343ed52d78e0e1e043b446ef8dba1bbc3b452d58492022405e83fca5a7021c11a47fd91b61ff2968c1d9259f02cc06952cda59a087c10c906ca59b440c10a909e906320c48e38585241d20c62bf858123911eae078846885770d1415d4073806a0dec03987ab1061487e1a0921ea59700d41bd52c986de018c05e83b8a58f0afc3d452c582ce058c1fd52c390424b0647687f6a57f06bc0e080d2a57b224495dc8e30f954a663559298a573190492788588e0f1c1c3828572841b07b410647a983da1ea295bd2b5238e4aa48db52b5a56a10242038fdca56b47c420a8fcea567085486b52b19e9e3d9c2038f5ca55f162c37485d4a55b068406552ab82b612fa954c40f080e3f02953c6130c814a9630981f9047d496629d80bd24b14a8e7a78f67082a3b6a950d2a1238e104c7ee52a18822105c7e0529f9fb2481c20a91c2a53b20a444bc899112d4a6e1a282dd243d4a661a281f90c2608fc0d182bca52f1c0c0af830aa52b19a4078827aa52719642b986b30d394a262ab92890c0d23760ec80d28f5723743d5529191561f72947c71d082e181a946c797105d4a2e2ab92899152236c44e52878e3a11ec34441f583ca00e40fa52858bc6180a941c5e50c054a061bd927f8c0e49e641988ab919622aa3f6d2790fd949f63608131059d49ee0f281f4909b213493cc8db105d49de0bd809ca4eb0064008807ea4e704fc09981c2a4e3161401f847d06fd49be333871504f949b623a80db021549ae2c3829503e949a60e581a70a861f54476888ea4cf0dac32680db08b549963ef87c391661f0a370c84d11b61eb236ac6d50dc21da2931c17b082e027a930c6d1101223b4466525f8e12135a92ec6db0dda1da2304c59f0586019410746058c12153c3024135828204d40e1525b86da0f641c740e181c603840e152598c5e110292bc53b0c5e11121c5c36d0715495609482ef02a5494e29d8440908722344215241a4821fb2928c74b0c8223ac927c8ed116920ee46d884c87230db41c847978f2e20ea91ec36d2479493646d87eca497008408c48698256070a3cfc79f10d120f62c9839c8fff1e7c3ff479b8f3620f2924c36d071d491e3d187f2a48b181c921c84d2483236c454523f8ede190291ec58f072148ee019802f1f2d214e07281188f471e8c42947ef91961fba91cc0e7023148de0679235912a1eee45e87baa46704bc096802a824b049c092802aa4631c240b384d6a45f029c06647a980d2083a3d3c53707e211021acc34106b11a86309877b0a5e029c0e78545111e22543d487a710f61eec45d84bf0196103c31f469b8d42157434d522d85c60b9c16c8cbca31b058c0b383fea2ef48b48c6841522ed48b62078409230148ae23b846b233d48a653b9227889229d2912c06100ca070a911d221244600bc0198f78a447488477280391da148860188037007a3b4a90fc1d106ad) (ReplayFast.packedGroup 6 0x49a678984dd272e3efe0eb854c9e274e5c9d0926918ce32bc3b9832518aa3c4c9798ca69e2732bc37d877303a63efc5888071039a0d6441488230f7a207c4628725275e3c4c2518147193a325c0ca88f126953efe12c824d19562fdc2a686130a22146c7df8c84a75f144428d8ca1190a057c25f840f019d4ea602d807ea7430cc49cbccaf17024e5c5c09269195e4e84633833f0ee607241ac8829104e225c3de881f11764dc465381dd27520d2c29a93951622128c64e8c971e1e04ec9d68ca102e2070c05080cca75b056c37c93ab889212f29d4c071272a2c429d3c6110c814e969b893a3912e22fa9d0ccaf170249a412a939f9622071c9cec0710496095c5fb8cab014e1dbc2e092a727374cd4066539990b21eda9cbc503192d4e5612c824d19562fdc9c9c5c1254d4e4630e823ea71f167c981538b838e4e2a9c6c0cd266a19029c5c0950306033c9c4c7bb0f9d4e1e3cf8834a70b0c6c13e53838df212f29c0c72526ff2314448537da6de4dee91a80cca5e707449bd5269a4d2319c9798c74a6f70d649bcc829112e4dc29bbc8370fa94dd62f28fc926c71fd43eb5361884e10841f88524a6a72284447534b82ce3282934c33124d1016e02c805b03854cb626e854ca60f1e843ea5269a60e31d46578b8126c612ac6538c970ee24c6c44a87bb265a01ac03e8b11039649a40d180cca65b1dc412a8b1103b649a4996811b01ea054a91bd23726dd4ce60d388a4a65b072c18d825718aa32ac0ac932d26dd4cde065863f266b1efc46053298c46110a934c31b049631545fb834302b2029c93453098b0a4d4a983cc7506b6319c979d361195d4bbe27a8c96a5d7188c32452e18152033296fc77109fa4dc296ec8bb0c7d4b5640e889aa5a703c4334827ca597003c00d8118a5571c8c2bf8724848f0d3c12352a189d64cda94fc1e9260d4a6e1b99308a4d314b4934528186ca4a02350c4e10d414a663549334a51f0d3496f407386ca01ca943c37125a949ae1709298a4c707b49a544bb8a5e12ea2a1c7770a8548be01b9262a3a715fc9434fd38afe4a3a47ad2a1253d23ce29b933891e314bc99448ef881e474a476c41525e523ae1a38fd291c714d497048e186824b7246dc1e525d5234e1b292ee91970d9496548bd8bde4b4a44cc52f255520f61b3883c911b00f493548838efe4a6a11ec347047908ce0f48232846f07a411b423583d208d2416c1cd245d0e661b38398873f0d9c1cf42bd868a0af211fc347047d08ee1a3823a87db0da41f642b9868a0ae2135c1eb04d50d5e1a0835686ab0d041aa435386820d4a1bdc36506f50de61b2837886ff0d941bf445986d611621cdc36707350e761b3839c87430d9c1d0445586d6115222ec36b08b9115e1b58456897f14bc25f44338a6610ca25cc52f09711f2e41687ca905720b4415481d905a20723f5c82d0fd51efe41687be834f22640d34871913221c23e8c8990fa1218644c8860903f226444147bd91321ef2006c81f00191f8e40f87e28f6b207c3da4803903e200a3d0c88d0f411ece44687b290d7223443548bb917a22ea42fc8bd10bd212645e88488fcf22f43f3480791a6201a43bc8d310ed211e4698846918b238c470487d91c621f2437c8e310dd215e4718856902b238c40a480591c62012450c8ed11411e9647687a490f723b443d487391da21ca42cc8ed10b1204e4768812901323b440448b391662312445c8b31115204645988109113232c444484f9196213a3d7c8cb0f5d1f6646d87d88f2b236c3ca486591b621923a5c8f30e95229e477874a914b23d43a548a391e21d2a450c8eb0e95155e4518556913f22842ab489d913e155a3ecc89d0aad1f5e45385568fab22942ab41a78fae069a3e5c7d9034d1e963ea81a6801b1e9400647a18f4200323cec79d00191e663cc800c8f2b1e540064545839614b42a2889111c61f2c0ac818111c21bec391888f11da204c146830aa6e7011c1c8430986860c22185c34306150c361a1830c897b14bc25e44898a621222246c5310919122e298848a891f14c424744318a6610c221ac53308690fae1b483ea87df0da41f7445b86d6116a9b8c52d0a8514fe296853e8a8314b42a0511783a2445a1c7c36d071d497e29b925ea60707b4981530586e64c12963c5a9258d4dbe0e792daa43f1dfc90f52f18bde4bc2962c37125891eae33487aaa4e30d94938536d8b0607d2937c1ef24dd4a5e1a19296a6d7163492d52318a2e48c2124c34f0491111629d8444871b0db41c644d38a6e134a1c4c36d071110061b8840087f70dc41fd43f986e20fe221fc53b087d10f629d843c888714ec22142cd869a0b32168c34d05a10b4e1a682d288c30dcc230431786960c5a107c1ed041d082e0f6820a842307b4108427783de09da13dc1ef04f511a61b9846888c70dcc231420983da08221dbc36f076d127629c849c85970d3416542cf869a0b3a13fc1ef04fd09e60f7827884fb07bc13e43b986de0ee21dac36f07690ec61b783b087670dbc1d943fd86e20ff21ffc37107fd119e1b9846689b714dc26d44d78a6e135a26ac53709a9136629b84d8a31b0dc48c6454d8a6a15329a3c36f268d4d0e17b9342a6030dcc980529583de4a5293ec34d24f918260f68608a6d3011c91e53678b161a629b2cc9709ea329a9b1c4fd0956329a9b0c4ab192e)) (q (ReplayFast.packedGroup 6 0x55aa1bc84f0f3950d60eb93f0a867010c02d802aa8634dfc9b8542f808a0e2a9e5c709279550b62ad856b0d3950ae43b8892a8533d9478782171e49509e2c5869ca84b14642a6542390fa2242a10c1d70a364fc2a0fc359030650763e88828a78f1e149e3541b8152032aa0cc63304b9505e9ed837ca66f17fc99b4fbf8f0a3efaa0ac12b0939504e0b081630055216e43e885aa8231704038938ca81f163c34e46a182be1c0c350540d8c0e502e3da88b0a8134fd49b746b98d721da2a03c3e5280b187421954038cc61da23d1c7a30fa9500601d809ca7ff1e543ed927aa66f029c3099336a7fb05640c153fb9126211c1e453f9838e1ab496f53f78ebe09229fac89511761eec44792c1014e184c95388eb043a03329f9c1590df60c329f8c78f0a994fbe1bb91b6a7db163c92448698a7221a29f5c77327d30d6439293e7918a208a9f2c849112932160898c84a7c721dc24753e18e12059c9e552f3a5e618fa9efc3e3086532763be8c9ca7bb1e1428c934aa7b71f8c41c53d9a46a151a9ebd2c10f6d4f4e0dd8152a79f1c0c1f284bea77348cc16853b3815610d29d7c1c909fa4c329d0c71509b5055e0ab8180a72f1abc091848e8d5b1bec0ac834309fa1dc40e5852d111e224440992bb118a0c34185818103061c9439192ab0106179432780d9012a180c454924d0ffa1f6411a82690d5a186c450538182520b3a977c61127714ab6054843507821902657c0a7194f0d649ca80ca84eb1c3c0b48275062d32769e193650c7d319e43d87c897031c943e9c7d311d1190e64e833d0c851dae0af87030619190e3b58ca717024ecc3b58ca71702072c986864318cd32763b58ca7195e190c9774c9782be12fa642c10f005531d62cf8c4b80ba08325fbd38126e1190e12b864296234ab40c1476b8c861e3c3b5825916223efc5c081dd19391dae321878f195e1dac63387731896075c2a6851b0956321464b8c7506ee4e5c5888071039a0d644128829108e1ef41e5882d0b5a2fdc9cfc6250c914e5e12c8642989732bc3b58c670ee6190c3c78b8103920d6441488230f7a207c3e888c509564e5c6259268a72f31d463381c9190a09645888095272d4cb62cf820c8ed70cc4657876b0c8532863b98358993b153499693a0989713742868ca1192e056c37c84bd030211d4391476b970212ac63a825b273d190e625876b0c86327419e87929957059c26c4c9d8ed6329c6258b8118ce072c9e74c8d8c2210ca625c3610c8522de03880cc8f0f11d48e0476b8f0e190c3a8874f0ed632ac3c88c67116e146c2558c750b82312c58881cd00e20d64412884707960dd42134c4b83ae12ac63a85c127a622fc460886110564f141aa819b05aa0b7462584a302520b4464e93af191a02cc22192cf00be4f562d483b698ab06d406948b79956190c3c88c670f0a32bc3c387510ed62e040e493c3104a20a44118827108e1ef440f87d1118a22ec45b93d51622315463a85c100e2190406686110142109c646837508860e4c1e353d59702319c9e188271176315463a85c127a74a9c1268bf6a783056c27893558df212fa62acb8126aa319a45bc4dd0a1a328464b815b0df212f40c0847525e91e1e3218c85116e329c62a878727814f461118f6698ab0d843c948b79956190c6428785195e17fc2a48c9709fe481a321c8b7067a2e0462a8c670392190c65393cfa7664c329e6c0a90c2203341118640a7970fc426c53c980fa4b42321c8b70c864f1e28c9268a73b160c9b692910c0d49a60ee854c98ab0ccc45bc643195e22dc62a8ca724d24bbe63381d125de4c32934c331116d3c4e1f8925898ab075c28d854c916f3c4c6558caf0ede2e0445b8ca709fa072c9b8930d111e225463392c1117609541258b1117ee184c953821711d522de5c08cab0c8632bc3b788b718ce4f0c4148827103e22ec2558c750b824a9c3208bf70e8a1844646925907c60fc4650815b09e212fa45bccaf04aa2c440e384ab273a31d2321cf1324d222dc3218b81066a319c9df8fbf194d190e6558c750b820ccc63381c90efa4f0c4148821104e1ef440988bb0c7a4a9c3208bf70e8a0c9c62a8159061a4b641269397162118f6321873f0c7922de655926918ea17046428caf0ede17fc32188bf116e230444b88c510564f1c5c093c9194e13e49b8872503a21bec633831d18a94f26642926918ea32ac2e08caf0bfe1dbc32188b7118a230441593c71702075c3b7832518aa1bec9968724a78f32ac65785ff0ede141439286fb18aa4f0c18d8c66a78707249e25269990a32ac2558ca7278632bc9348b81066a4f0663381d1278149a60e584fb24d14f0e3bd85ff09f214fc4488895118a22ec9e153c58efa0d629e1c7250e8a18fa9cac7bd10513c4e789833d27294f0698684f3192d4efe0e8877f06b24eee41488970a8d3efe28e8fbea72b2e049ca8ca727664eea9dec77f06b14eee5c09395194e072c7899269a61a49a29dcc0a908654ede2c585d8a76b22ec32053b389ee325a9d8c183257a4dc29cacb8103ba4cb40ee8f13272a2c449d0854ca75f18441ca8434a743071c28c850f190a328404a815b03061f3c3dd84ab18ea4e5e03880cea72b3c4c2558c7504b232ac1998c6703921df49ca835926cb20ac460534b83be1532934c33318cd3c4e6578f1324d24d92979d3a30a8d) (q (ReplayFast.packedGroup 6 0x1a2434395130f8216cc2e18a5d0bf2357a400c64d01b64274146821d20f2083c15a880088b715641118225043a116c85688c920f1116e10e82250c9a036c2ae855b0aea1564538845b04fa20f415f90a494e315742ac827b041e20f6150906a88b70874112883d06d63e4c3f9886b08b2116c24084b3076e0ffc5384f938606531c7c982bf20fd20f61e080511abe103c84083ff07fa12cc214845b29f220f2840d0a3057e41c2538c3032142431c86082bf081e41bc8408a710b2a4bc27c9c30320f2531c83348c388b212041db90c290db230c11195592a8e21b2464c2bf041d21b632680db10da232422c868709021b1c1db8f8f05423e4c1e08c6caa8f556406d9546aab30a0414a829304f63e3c15f9557843a3e22461c8c3051a0a547c648c38c9a036c1b5821d04463e247c68f9f041e07ac15a82691f161ff440185e511861f5c2d98686aaab3da411190d8aaa7103c1f65551857e09eaaa6c5ff1aed552e2ae90552a9648748748feb1eee5534aa2c01305120a3caa29171234e0afcaa7c2152259553606d802d24c9552e46d90d4aa9321b4aa3c7c702114996932936caa8b0a04144827b22e1550620a837aa8eb1b04a3a5245810a178c207924507d9537601c80331db1388e32e8e1b89824c1270bc589008249ea708ce111c35385613487fd0fb538467278e231c2a385c7084e298dd63896157869a83ff079c0ff8201260d385e1448e252a8a537470b82af2a8238a23d2cca10f4a2082aa2ce65069a0d3c62381f917e5389623c847d1c4a38a4a6e8e172a870abc37592e6a83f0724a0f5541808239940f3888d01b24992a9fc0df0cae116aa9ec0d9020554ee375869caa731bac34d553790562362a9ac26b10061f5aa99c77906ad54c620888d2aa5f13041fd552d8ab615ac34b552b81b200fc4004e239c46393aa94c5650aba1762a92c37f24f2180a711ce2329bb084c7324e239c3654947088e65008253740f38e231c2e54ac71482952a522232a95c34b069a197c1528278aa5311d406d9264aa4f123c1c98442aa4b0d2c1a682a728a1548e3638686aa430d3c1a4825caa3f17947e9551da522180aa7fc08507d9399673294ff295a1d9c3aa834f06924afca8dc64904b954663f987b32991545e1a78349257e0972a8ac65d25f1544e06d81089087210c3ea52f18bde4d8c97855118fda0deaa87c0df0f29543616e8cd4aa171304230512588fa4492a84c6c70c8517e62fc87d8aa0f09e413b856500360842a82c119067a1a7aa81c083013154062f287d8a9ff53cc732438d801e0e32a7ec013072153ee2b183fca9f31e7c42054f78f361e62a7ac7a10fc153ce1a6834f249d52ce1bf94b3107153c665094efa83a06021ccc593073153b602f83b6810f021c2f783eea9d7021404e54e987b2176aa73c36700a21e82a72c65d0d2d538e01e8108a9c30f64a6fc58d071153761a5834d29b703c4334827e87bb0f74a6cc0450719535e023936aa9ab22ac30054d3a98a0262a68c4c10a4d533e32780d910020b84a66c109269a1a1aa65c65f04f15326041809ca98f17947e454c58f5e1f721cfc3c10b2601441cf54c38b1e0e3aa60c49125f552fe24883d3297b16741db54bb8b1e52e61ed838e900309a440087c5021152be1ee94aea96f1f0c3ef927aa96b1a1c46494b38fc649eaa58c2dd18b952be2c6838ea95b0d341a794ab80ba0822a54c6130c7d529e1a186fb1141529609186af04c20b5c15d88e1101220828fac77d194f07346534a3186e6288c5138a31146e28b422483e509ce47d2a01c6672805528e37d8724a94340cc8cc82952149527e04a81c70305527635486c8a9371e543e08108a80b02aca0254998342033296fc77103964dfc96f549781121082a2dc1cf0152516c2a354958b5a0f82a49c1710e2a135aa27c771289d524605680af0055523e0b18161291b01e403a802aa84b1e14a12548ba72a0d5aa44c159290f1bec18548e383c2238aa42c6bf05a5520e3b884e326e152063bf947ea837073ca0d547f839e151aa3ec6af02460af240bc80d102d2e062828b80a8f716241be547989e213ac6ed54778b7e4e9aa3ac131093947e635486cca377101447791bb082a47e2075c0ef01d6070aa39c5c1079151c627c84fb09e62f52a37c34b02ca070a9a7c62f017a110a340c58506f64d3c340544b8246512aa36c30d102b205441153bd83a24ef2a35c703192d4f8628993e0a66f056c27592e2a5bb14142ff876f03964b7c96e8bf68bbb071c3b78095266d176e2ed85590bb951a63b781cf09ea5022588c1c70f7a1f445885467838e1dec27b9408a8cb48d4065545fa8be05ac13b545fa52a517c13c546383964b7a40dc81b03015186a308be10a0a36aaa30c4fd09f22f12937c27d24de19a426b545f8cce135aa2ec75724de0b3aa2dc43328b3217c44a545785961aec13e545584c24a5aa29c261061551460728276a89f4dc49bfd37f0e452fde3b88bf6a89b0dcc1b884d4a8971abc15d5449850e4a5a1fac3f502de1362a22c3f128894f8e9f1885ca88f05ac0e154458e9a1d4426c81b524a5340637d86f91a01206e3e8881a9703056437d8b8103054b7644a874525b9151627e8544a887097c167544182b612f2a1fc1b509b11e8e21a84330b261e8c1f7543d813250ee3da8838a8731e843f9415781ee) (ReplayFast.packedGroup 6 0x135aad1c28f05263c622e9c5670abe174aad0c0670765567e0d981ab032956762f88400ab3716841da559780c6070a961c353258623aaa7ec1d5015e070a7a6cf4d29fa511c1e091c4a9fb51147a74f4da9fa51147a654fda88e46b2a59c3bd218552c68f383bd2419458e7978edb1ece4b64787483d907a4136144829522d920f641e9058a04b4094145828920994096812829522c545c6a589171052a40aaa58c28b0512418aa23c3c3077e478aa22cf65077a3d6a88ec3c3077e44729a3ce65042e084c7485339a5fe4894107530f837206dc956d40304f9428629d80b303853b3e272937090cf22244334eb19876029c5ab4ea784c20a6a751c611015220a441387bd10c222ec95680cc9d37189c2b941a98a1a0fc4a22854d035206b426c875924a539e6053946526dd398e05486110869395e04584c907fd384e02094b29c1b1d443ac873891e70764479948d0a6e511a702c61129f137f647894230a8137d60e581808f57073ca4146558396060a328c1c927f918de3bb91f88c6b118c2cac55d29f9155e32782688a570a541468e42890b0a9413d4105a1422f3a02ac055020a394c02a82230f56382a082c221044a3924a5d8df880ab01541108e0d1c0a0ef42bd85ad1c26562401b855701b60df441c87c7020a14d429b8175090a165202ace0d1c0a0ef42bd8e6700aa1bac0a48e390aae00fc06d837d10721f1c15792e70a56054498881050b2a088c1448dfc8b2b384c0bd8e568a570abc73140559c8e16b470c9589006e38141de857b0aae0df441988ab10721ed4417924d1c1a036c6fa83670b2a14ac0f28e93082a39bca8085e501064bb4a8194c90ca2195430182350f2a05640bc86370c6a029c02a93389c1b453c73c8e8f229e39541118e0c9cf3088472a4e0d82a23832736d4b1188d398e15f8e0386b60c023d5d4bb02a23a0a2abc557229e1eac2398eb48f574d1c7504557ab2e15f40f293471c0a0d9c2ca85390a6e14ec7368e631d4e0a5423a8ea306e61eac23193011cf2035401085650c9615ac2008e9b0446380c98182b504d21ffc2ab85ef1ce139b6acb857d03ca4d1c07a8e0506ce165429c85370a7611f49878e6d06e61eac23193011d020354010801b0aca192c2b5828908023ac476782692b330ad41074ecf8ffe155c2f18eceab2f4d1cacb8e4908fa397aacbd597229e3952acbd34708e639229a3d3470aba4c042c78eb508ea3b2a9a3d4b91c16088c7294eab8042100271fc5390a7638fa725c2bf06013816755853b0a724d1c733468788ea1a1a6fdc2bf04f6006c46445958b26165470281511bf6088c725559581b611d40844e85829238e2702c5950b2639841108e4a9bf714e429d8e05268e37ea730c5390a763a149a38e609c9714e429d8e4aa46f073c91b550183d215dca805589ab12394aac9c4f12b2313f46e7558f86064bb2ac6c67d1bbd562e3268686900b201414f55899c723af411182211c160514745558786b60972a1dc37f28760272ac2c1750905560e0ba8524ab03064c29a8537090955fe35588a0aa8f0f0c1de8eab2a8e382a725c5950b2638fe71f93471c9555f61dd9324aaf707443bf957986ae4a7488b5577a8760deaaa3c5390a76551aabac0a9039e4f669ec80cc88d314e429b8468aae7039413e55718a6a14dc27584f71b4955be257869a83eb15f40fa556d8cbe0394155827c91471b2446888a2a69b19349a6926caad71e7442785b2aad34c7436855678b221f62ab2c40906fd558e0098462aac3159413d555f8a6a14dc5ea8dd509ca376aaaec65f04f9556e20d9558890b1cdc29244838e321492216c485090610b42159338aab314dc29d83fb07f200442ad8390aaab14e429b90c0aaa7104c1bf534da69a1a22aa5c2d104f1551e1ea90a2aa8b072c9f49370aa4b1df430881cd2a274ed41ab54f98ef64dbc9f4d3a30c814f9e3d7879ca7ab1df41aa53b5a76a209a9bad3e70e4511a60738468a5e314e429b90c6a29f197498050c781ce118a860c3730f55428e02f83b2a1432f54840c4e317993fae3b986f927d13e4e2c095249df301a49ea4ef38a5a13d433b85431dd74c743664c5583523152538c59f1191231e463828b051a3b92463ceeb052a3c12446c303298d1f0e3e187b0870b011402383851de9116e3af8648870b011422d838490db1c24269438783ca22321c2c0451ed1024602280470b1e0e1c1c2858d012221b423a8f6910da11d486c886d08ea088c2ae8559243a43a47f58f772a8a231a52ec085081e0262463d36d0fb6079406d802d06d6231c896804f0f2a020c8a748c7801e083411c92d9229d21b682a886d1de9230e0a7813d038515d60b384da812300b400980112a9602442ba886d84463fea41ec28b204d16ce04285e32aa515d62ae855b0aea0dac77e8ee51dfe3b4432685b326da1f6c3f087df249a21943d988b30d121a1c38c871d0d8e3be4776883d1dd654fc25983ff0a4e3bcc0ba8085081e027241ec2a104fa0c0ca638ee88b6707942ae857505020a2c1488eeb1dda09ec13e82bf06063b9c774859526e9024601680130022003caaa809108b7236c78740918aba15d42ac886d08b6088c32680db0aea15641b5909703d60a342d987c510d649b446183c100a2357c04887a09003164c1e08051073917e62f183ec8b67231c400864d06d6)))) (q (q (ReplayFast.packedGroup 6 0x34ab65c6f902b613c425e52d5a8c64b549f9544f8cfe513ab64c77723f618daad4c0ff053d4ec6ad491bd833e0c2a8ddc1cf276123be33b84f5289d101620291bb11de105c20991bca763025427d93b0ad8f54dc36756c5aa6e572ab61d2d328e95b062ff94a2984b02a40538c24ad7f139cb2856bd8cf21db40e682e511c25aeea9b91f8ad731be467356b789c62e7ab5ac1d10a8d57c6462871e8ecb1d9401555798efe55e29c4d5f126e1031e9c480c6813f1ddc354809ead67234433c86cead6303c423356af8a1e1ce2b56cf4b077e460ab55d5c105225aa68e491e7077e3da2b53c11525f95a9607a82b2ad471aac16f9688ad4319e433e8b50acb319f4b2c569f839e5782adec7792b795a760e49688ad371794940569982b2575a40dc26110355a5e139833ea86313f4a1847658ece1d940748fbaa7cb4f941e44d7fa8fa35fab4ac5a107712fde2ff8bf6a13b400c146909cad27317c6268c6111e23172b48c65f04f55a3e059843ead1b1ddc3bc8d50ad1713946a6502d851640b2b44c7792ba95a1e2ff8d24ad0b13ac6a456838b420ec2b3dc5592cf55a068279057080e40fab3fcba709ca353ab3ec7790efa3632b3dc55b0c6150760e4965d283a05f2b34c7670eb21d943a89668acf317c41fe5677801e004405f5675801e0462b39c0ed061e09dab38c063076957ee35483952bf6123ab37c261289559b61f084a5077159ae9d195feacd34bfc108565b89ee55ea092c1252cb600aab33c6a92c9155a629695691d9d59962d686d0acc707e4a3e53b3872a4ecc2a356618b32175a9d9d4592765597e00e83b4acbb07241ab565b8222054ab1cc2ef2c71596646886ceacaf0b94abd565583922384a9b9640aca715942b58630aca314cc9e787032c8d593e16782cd025e08323e9c5030fa5588e3b681cb2c4559360ac92e2ac9707b40f782ccac4713f433c962326e15926a5386fb11be1c8ab23c87d114d59162cc85d4903752240ac881aac8720a43e8933e9d3718ac74d56418eda19dc366563f8cfa03fc04a8f86ac7b0b5cadb563b86ea1082b1cc271270158de381815f097958d686283bf21751b4e32e869c8d9f1b4c39e86ceac67236c8ff537983a21dfc27c93792c630b8c470562f8df658b633b8722ac4b19e43bb9624ac57072c5724eeb8eee19f42798eeaac53144c26c557983a255e2b13c67f01fe11fab12c53f2c47224c44888d1118a1b343a18fd0abaf575c2a05621a5f2136aa03cd911af619f463b4c879b6219f4643485ba79e216ca0344358156048c21a47d38e461f4c0c0561dac3a30ccb0fc67f0c85587633c867717e550c6a1894a2ac3713fc33f8728886b0e543578434ac33447488c5617a32a46141de91789dd73bac29f56158b860f2ab09c449240532ae28b8caaa7cf4f9c04e5611ac061b32b07c7770a8d583609882d2ac13425481283c1030d4cbe091848ca2e34cbc9b85095a2e24254b0490e8ac1720f486c8ffb051a425aaebd2bd0ca9061e0c395d6ac130a3414a909aa7c73c541458f3a886b4f8c21a54b3a9664352b03c4fd2af552c6a5891c8a96752cc85a560589b2134c0b592f8aaf313ecabc5603918a233ab00c77b0a8d57fe3bd853ea12b45c48005025a04a4252afec80d057957ee0d18434a1630f0c1e090b0abeb01041bf5177abea3d9a7ddc0ed03853ed68bb8fbb1f66101c7da54f581b253d2afcc13105a157de33b86d2a9ab53543ee55f5a38e57ce1df91e4abe348d40635261a4c251f2af7d1791e860efc8c25141a27a45041df8f2eabdb40241459016ab9b03b4ae64f3d90fa208a463c6f30bb5061e4638eff05123cf20c2c185032e061a999c0ff26653ec61458fb0abd70a54af4c47d1c2515163b88544abcf576c034862f2b3532ee1708cbaabcb019410755e385fe176a864c28d1fe142568648ff7051a4252867d0bd1f3e102486755e18eee027aaefc5130e7157760b88316abb701a410655c580ca5712aecc4111f21575e4638f18abab574c1ab55c19e1e570485a55d3aa6e1b42ae8cc652b6e3292ac6c6792b19573e3558ef28933019c24c83b6ab9b0c3c13e55cb8eda19e436655c9a1b20a1c84b55c7851a41a2ae2c2c3041d56de0e895b6ab873c641df90c8ab830efc86153e5a7ca151aadfc0311e11212642488d4ab7b074404f55bb872a123aadcc0e504f556de3bf93bba776487aab4c70326a5027eab485468137027c000809aa6ef4ddc93851fba63a151a859c8d111713e567ca90b3081e3e427cac415080e3e528edd1db23f610247f6426b8c9e0364135410b82160026004809caa4703642ab534d88ea4d32932c03924c9533e14994cea503160494054478af2548a961c1cd258537f626f8dfc9de71db47794caf839a32ba943c34f250d5116a239444a61f03b49874ecf83963b3a73cc1cf1cf1384e2c48e12aacb00ecab255538076554aa3cc4e528f1501e0559406a79f057c9e7530d839e4c329d6c4eb275912ee27584ba8a8714b42a152a5868e4a92adac5892b6955c62809570a9bb0104a6e4ca1839232829e5c513279523b61b288ec917b07a445e532981664ca2918c537246156d6020837aab67162423c8e12ab63020c2f28234ab5f13041ff40e181c20462ad6c5990b361da2ad5c65f054a1a721eec58d07b956a635582baab4f1444a1a55a582ce) (ReplayFast.packedGroup 6 0x26ee4dd8ab515c219f44ea49bbac3e2ac433c89baac3f19dcb0f57898cca19843b450b788da42da86dc47121b55e1e6d08c7b0cf2367abc2cd5f1b260e546cb57838b3e083abc0c65b0cb21da2bbfc2af0dd24b9ab5dc1cd0ef25aec1ab577d8ba2192245bc1cd116d4dfe3b884f50cfe1bec9bf853ea72302ac9c8577ba576208c1a953bb8efa4eeabbcc6b30d6215cabbbc393269d5dd6308863ea9170734a4550b3a166416abb9c1cd01521df4308938caee30bdc947548ba9160332bb7c77b28fd5db63c08738aed716fc3ba80a7254e1fdc95257638eea51fc449889511a222ec36490c98e8e19027c6cf79051a3e3283ed0c920f95d862c1940cad7b117c26d56ad8c26029ca0856098b1a49229afc67d0cee31da90ac3b12d0637a62d287689b875ab48c54b3388d611dc90a41d7aec609340eb475183da09220ebc51b11c6075ca10851b2ec612b425184ab1f7e15343a88b330a6a4d7c2134b33866e0c9411c81952b3e109c0da816702c60584124842308c63be422184010ad609f459986430bb65dac86a8fdb1adb482c96c914696671a6c2ed90951bd20b540a88301030e4fdc77c96091ada370cbb5822316663ffa9fbd3f705a537a62ed869b212a054c022807f00ba0b2c91685db2216370cbb58b330b825d842748de896675af46bc876f16654d7e1b6834f021e04dc08992490ac202e49af576b8b7e170cb5e4dc39b8616fc2e18d8ead7b5af46c6576980c60ecabb3c61320b55d8e28d81d709565d8cbb38195084e31541b6948f0ac20e3abb3c10f0226051c069842706da49242b09490aecb07341ac5763a8420cc412e4dc396be356c6c88dc31be65d7e0e6877d2ebd5d866ee8d3d169e36e43b781cd2ebf3a8c1ac54058c2608fc3fb905b8eea416a083c61d280a041c11f521389d21124909575b8c221dd42de8641117222fc43b975aaebb04a40a956bd9a2635f459b8c732d7a363aba4d74920a95d6e43095faaeb3197423057578c262282b2fc5bd0da1418e83191d8ab7715a4b2f55258d5256ea6b6cd6d1af22cc46bb8d0b0b7e5492baac07f00b2017c2214d85a1661902599d75509d22ccc6c28d0f1b06073433b82e92d8d5d5668b8d8f167636446c081cd05d216fc35495d4a37b011c1c542bb904a20844068813237a0aeaba9c7590e9a1922b6cc7752db15d46b5882d2ae9f1de49ddc1d127755d362e585c50e0d043609482d2820f21843fd405580aa3af2001c10d0006041aaa2c77b2a895d2e0d08432ae9340fc1de9048ae8f1dec3b88d58ae8b13dc26f8b9eae8711f49ad57418b8218f294cc4df25315c1e2c49706ad1b1dd4b4656398d7658e2655c709195557e636095f8abb716a4aed442d8a6610b2a9ac1eb2a695416158950494630dc451856e1ae825b84692574185ba0ba466756e185c232d2af3d6e12c0132ceba082e105d232ca2d1c5a32bcd5d0666382dd1a295cfe8ca9107042e4292b9ed1971f6e10548bc573ba23e084c86a57398436088483a5737a222085c857573588263eda885d10b2342085c854573381165672b98c22d2e5f1f94412572d842e3f6ab95cd391736139469b572980ba5c0a444c507111220cab93c4ef09f6373ab92c08b099e05ca7e1c4751f85418e90a847320c55bfeb9296ff20095c96238847d1ff95c8e01f80411ff55c8685a971fa22a085c8e253518b0a00fc23e93510d155c6e8ff91df07823d820efc1df259d336eb8d82dd05d2336ab8ec5a304154d8e2f7936311794e963bd93a50c7d4ace89092b31ecd5c2eb85912b21ce08547ba570bae163c5c10b8f28ae17088cb855715ae2a4f12b8dcd5305c232e2b8cc47706fd5c5e2e185c11bb95c569b296d49edb11dc2358f6cae273e7410a8fa8ae23087c10a9110ae1f086483d570d80ae4c1ab7cced5042e3b7aaabd5571f393ffe86d8fff08ea4392a0bd00f042a5be29adce170b120104a0b50cd8b0a4d6a838d0cd043a41c2b85d079043a439a837c04f00a241ba81ad031207611c481a55b581b611cc98853db9c2e4f6cada519fade6467c78a8f0104363c1a8cfd19f0442084c793519fa33e3d22b84d64f04155c1e2c0857b21cd5c162be85830b12475ab81c5a304195c062d182430419467e10b8f1e9dff3bfc23e8473233d3bfe8c1847522f501ce02880729def5c047778ef708e23bfab80d70108fa11cc7b657019eb211d47a856ff88e6437ab7ec64f0d115bee85d906d043a3c2278dcf31042e3c6ab7cd00f043a43a499d9000adef42dc7fa8475217d5b1e2df96c6abaf072caeb5415a82a12c2b7ac2e91a0d5bc6b7696f0ade75bcc1128219223d5bce8ca821d220d5bb6b7996ed1e1d5bce10c821f20e55bc688390a5042a3d0ab77d195220e08747a15429adce50a2b76c2131e495bae8bc8f43078646526d7c5c30b8236bab74d6e9043a088c83356e9a116085487956e7adce08741119072adcf435410a911e8ecb07bc3b25309807e11f498456b18cd25ac2b72c03d1ddd50362f28083281a0262b71c2df2af55b863bd93e8ad33072cb4c53b58efa4ed49e156df89ca3662b6ec159283d5b1e3bc96c706ad5b6e0758462adb358042de93e8a0b716f43205043a0b611c482156d78efa0d5ab6ac77d0c7d5b4eaff93a3a74618f2979c77b25e55b4694e93bc8d271a4c37a56cfa6ca4f12b66c1ab0376)) (q (ReplayFast.packedGroup 6 0x254228eca4714ae1dbc1b68371144617fc7ab8f5f2eea102445f87bd0191134ec2e851d12410096c2e8a471242009451b84d30a3b01c428e8a1a804b6174523892130b6289c0128071143612ac51f84af145a293c26f85bf1c0914761b6836f07c212bcbec40258966291cc2d8a270152618c51f8025191a218c3df80cd038e254428e81d7094628c2012c029003e009400b83e52fd614641b683731e9e3d847b1846b14596176523892130b6289c054801f002e01ac03f985d14ae134c51b9863147e3efc0ee942512a2288c0e383e5019a4e64646586389a628dc0e780cd0f7622549b784df1459134e1b8837319561c244a884d309ba144c2878a23147e618604a9236b0bf1454a26585d80d6291cc2d8a270f5612ac51f585b8c5e616a3d5c0a9039e03343dd889526de1eaca3184dd146e51344a8585b86de0dc405e8444b0b3129c55c58578dce509aa26c1672899615627f84e71591614e311843ca4af02f492b585193d651d454d584faaba4b4c076925eb09b1adc16693492c9d612e8de8194a19f074ca374f959f2a433ac24c5031781611e0098011031a05cac22c769099a6052424c8490791467681c917f08e64672c21c12905e60b44c20c5a50d8253b2c1fc2f32bf102360b6808cb07b1dec2de93e4b077072c2729170b07341642399202b06f170c9f2583589c213ec2798bcca2bf169435a94eca047408c8af58338cba1a7ac18c4c10a4960be289925eae0b5c14b8390bd0aee42eac16c68d0d2215cac15c193023160a6bf18fdaa87b23b401d943cb04f0ee42b18400b04b021404c5823816602b41fe454f8076020c04c87ad0f6a493441c82350a9e0deab4ac6232d2902461c580910711508e0ad9422b043167caf2581f85c231029fdd3fb2c0151ceb008893108e51cab07c1cf2c1d607677c934eabcb04a4af24f739ee6000ab06c6c12c19457e8af90beb0371304b585519aa32531ac0cc1db2eb9205e1309455102e512a229c05106d61e5c3ca8453073d2276028859306d600bc2bb81e90106179444e87d50f361e84226839eb01f1054c07915ab02f17cc26383feb02b5e24233418b8992062c29149d58c9a2752c09c29524c9603ec07840329c2425cc08c22322d1603e79c980d88065fb2c05c4c108cd5dc635b9770a72b4e54064580984da4d0ab2fc6a92cbd601e33c8728ad875b0c93e54238396139496d94230979554e060825ca7bf11dcaa942038ffa079c32780d90fb21e54101855690bf20a4430861101524f7c21146b98a721ae2219d40304fd066e1f2870302be4f3cbfd88810336217c219580582b20c22a66c64d01b65332c01c2410419033e187827e819303240cd80cea1931dd4412882711a222ec86486d08e3f19d42fd871eb0031dcc0ad84f1283d5ffe05491f4affb13841f297fba6e2508c25f546da7860564a3656c18ede5b02bfcc5590aca1a7a9d1d3a326dd5fde174921eafeb184cbf9c77b27d25dbabf8c4c308c140d677f9034afcb18aca765787afca3f7a643d7872c3e321abf7d6b128e95fb61ed942eafd7288c50f802aafd316fc11657e786da4ada134c0df04d15f968e48415241d5f8e8e2841524155f863af972905a15f7e33b91a2a2bf408c8af8289208d48762c0857b0b0a4872beec41521ad531601c927b298a025abedc5630ab61752becc5670abe1752bebc5690ac217527ddc34d025a3eeca4dc6b7059d0f3e2c6859d079e1762027c1e7009e526abeac6e7276d4c3e094834d0ed24a3c16982ef062a4c3a21ac61d0869181e2f28606afa72eec6d084fd1b355f46a0594c8ae1b07a404187948f871f0c08455cb83ce5c328b7d43d119540be1ec9322a05345bc8178471205145be23e847322dd4ec616d82610d561bec9d888cd2b954ec6404881327615f3eaed80bd00d14b7e27e92dea53b5dbc94e96d6af9b13a4478544189d65102633c4eb266e319c478487590fa21d2316c34f0c5a1da2bd9c78524d105be0b797b2af970bf434f57c582ce5f22390d7c50e415f260e98194af8f0f34bdc57afaf5e110abe2c8e92f8720ac1ac57c18b3a53b2bdfc58b0c9154dea9b86caaf7b22a494157bb8ac215c434b5603ac061b22bdcc58f07115ede2c58696aa9b35ecaa68d5eaf6b0bfc12e57b382d600aabd8c43d087e1d7cbd7c1bb09395eb638484daa87f10f421f8759287d4e860b893a08e231c343888572af57188c92957a98166110abd3c04724915e962518dceaf47124426095af0ad61182bd0c71d0c095e7e4458508af3b00ec1f5884d06f55e6e3c48648a48b10e4b384867a48a19fc9b643eb8a6614bc1f542338bca08ca22ac52f0a62193422a45078a5e14c4326846d0a0e219c22a45078a5e14b438e846d0a0d5e6600d92f8af2f14bc29884710c9a234c9c38454873314cc298839887d702141f557958a5e14c406d8456873701441cd57938cae1172134c65704d15e462f183ee80130024081578f8c2213dcaa2542bac0250ac24741078156041a9b1c1e926c55e3628788e2af171a343488e9aac6b0d3435b8768a96b1df4b56406980d25e2a912c5cb0b8a15ca849d2250421408e84982950516408a9a6c17b269942c6a5a90b12c695e2e2d483b4a96b3c5478483bd1e15424e7fa828d2125501e2b1855b0bb12b86a0182789563501cb0f8c6d0cf235e24eac5872969) (q (ReplayFast.packedGroup 6 0x51d44fc851f2dc600944cf861d2f622a4a28fc36f06e64a6455d947513f21aac1a19569084a25a219ac6a10806286c38c834315020d8c19a8a9d12062b0cc49852d0a3e2a2cc2d97ad132e24c430981cf2ede5fd444792f30b5e16d445086ff0e024a2228fc52d31260d0c308851f11421bfc38086111206100c38c874b2d6a225445d81d106c64bcc32085af10f91d2e1998a228a3f223c98d842512c10cd650d834315020dbc1b9852f0e060cd45278aa53102229440f874b13ea51d455c84490a3d1d2e2978a1b31022a0452788a510f22a9431f8ab90e9612945528a1b15020db42e98a650b7a626c23891c48e9714bcc408a4f114a207c28fd4410806147c3d5463f88924cba19aca1b150218fc3a597ad066a18443098a87130e4a6426f8025113b5b8cc4c433594362a041b78373113a0cd4453c6a90d56614219ac7030a5e0d0c4509569111e2574b5a83351445227650d8a8109be16fc516474b8e0614bc1a18a81125a4a6426f8a370d561d2c450888f14611d2e30886131252616c486463f82be1c0c29783431502073cbb7888f0c7e1aa46fe874a8c7f5dbc447852f15020dbc1b9863f153651d44f586ab0e972284308861330fe2a1a31fd76f111e21ec0e7852f08061c6426f97fb097a113c3a589010c7e1aac45086110c262a24c2d89928c7f5dbc44a88bb111e0d8c44e88a10c7e53e435385e310fb16d4944474baede226c44781cf06de0dcc3a5889d11421a8c24e811b0f96029c054887c913b1844309887db132616cc4a474baede223c0e786ab11421844309874b004a0b7c94e474b86de0dc41b997b1130d1a8650d834315020dbc1b996bf0d4229cc53d8a7f30ce29dc49392990a5a137c381936f2afe29d2350ca8106de0dc41b997e7315a1a845568acd158a4a64bd88aba8d435f9cc56985b14360d0c540889d0a5e1c0c3508a4f154a62043a588a709ce22ec43e905b11e229942528ab88d431c0c297985b14360d0c540836f06e2138429f88970d42623445246a18d521aacc4a86a1146d22761a18a8106da0dbc1b88373153a2b0c4cb9893126213cc296853f014e5fd430981cf1cf2223c44a93a5258222843dd840f082a08f437f80cd235622748dc57e794360db4bfe80252fce18440cd8a9d158624c427981cf28b64aa49d257fd94365ff40cd8a9d15862b1449884f30a7e0744a2d8895274a1eecc555891a682288abf3cacd158a5f9c4cf56bfaf5a62b4b5f824d312262be308861d133d624650d819b153a2b0c27982553121624e1b783730d521aacc4956bf8a66286c1a18a8106de0dcc5398a7b14fe619c53b929909be1c0c53a95ff2aff51d4447957f13c5066eb5f84e103355afe1a18a81149e5afc55257fd8e8a18445668ac503a2057cbfe58ad94360d0c5408a87151e2a4c545852d2532137c38198990a7e1aac44b88a50c26261cb718024b157103ca0d58a7822a629ac54c36d06e6470423e9202b14f0dcc82858a5872a477a540c36d06e2426495b8a80b0bb11c47ef55258b860b84b4f4431911e216444988772a4a0e540d18430a03f009449f501986de0dcc354985c9fe33fc480c828b203d62161b883731142529c37c988493530dbc1b986a90d5626a29bdc1cf26f5628e2af85670bb162869ba8ca0a76718749d9589f8e9e4a3ac4ec6ab13d9626e5279887310216f44514a4f86de0dcc35486ab149d5d2e430881f07ca5d2c9aa4ab78a6214bc55b589986de0dcc4f39475151128de1b78373146d625e12a8a228d9b05749c146378eee0dbc1b986cd0c6e6176355985cb12b0dbc1b9897b28ea264a4a3c36f06e61aa43558946b1272adca3a89f0b1234cac51155f1abe22242b31c2d92cc55c563089714b11f4fd4a31588d8c1610f2c45c5bf24a162263b9948ab10f0d041a380251335621656193a11421620e3be8640b10318443098a8f30b6266ac32c0a9014e619228fc9650a3e29eac3fd85b131d60ee0ad983a93ab00e44ea54efa9de5d92c3ec613152561ee50693a1156d61e60e4815b030161de37c87730e45205640a9488b0eb06e43b449a9935251d44df58738d6e0b32c38c025131d5ef692697bca4534e34251851924511176298852f08b9031e0c281c7018d61be12b8a22b0db178c2038602aa235444ad8586b849e61a69a29770b0cf184c3089865930a616c53758638b02180c93c88cab0bb27fca3a8ac0afd701fc7a657e789c2216abecc51310d95eb61b783712d1d5c4e1b883732f59555e0e780caa8cb073ca329370a92b146c20f4a2386da0dc42108a3f14454fa61b7837130a500961268024a71b143c436509986da0dc42104f5f8b821902212c36d06e2147c2124ad98eea02a430885bf27192b46162820e94070dc41b98a032742298a52bd55704465c4a527c9f528ea2ae2523d47513c528fe1b897e6946f245ca3a892e94631ddc29f4a2da7d214fa513c4f709be2424a2689309437286c568877b15b1286e3ba8777159900961258024928f251ca3a895e92a3439484c8287215121b61b8837310d9248630892f28d5b518c2a286ac8fa702549fe4025849e00923d5c36d06e2107228ec0ff0cfe1f4a269c5112899113608e844d09190096c2d8a27148e184449080a906da0dbcc2e802514ae1dbc26987ab147e14744a880cd28221ef450d88bf292a19024a8c1c703ae) (ReplayFast.packedGroup 6 0x16d44ae86770ade157c0cd869706da0dbc2558953314652c22bac5750b6a2a042d7896512ba23bc012893f1446095c12a896928d224222bac5af0aea51344938aa5158613a42f349278aea1eaca2685af15020dbc1b98a7314ee4a6453a947513c64ec419b89b68aeb0dc41b9819b213214842ba8a810b5e29cc53d88ef144600a44938129065a0bcca2e4927a1322a042d78a7314f623bc51189e327620cb44db4903b15e61f44c348ef8df6074447745e78b5e2a0433b85e70df615bc2af819b0d2e0dbc5278ac30a5e057c4939355125e2b349f48a8f120610ac8f349038eda1bec1a188a1120524be33b876d3136129453249278eda21ec481c8df2c5d179e48185af1502249c2f38ab9149e2b0c4fa89298c7e21d4be645e79206179c493cab7150216bc3b686fb0686227455289eb120a2a1c4938829114a18744c789290049240e54085af0eda1bec1a1836f06e651d455b8903113a2a944828a87124e229430e898f26560092493c8970a7d2416c2d97ad27d2263c4968aad2ede184c9a9490386de0dcca3a8ab7150216bc3b686fb0ade157c0cd869706860dc433b89031572293c56197cd0892207c8fb91e9114a10acc408a8f27d22b32481c36f06e651d42f3c5e70b5e1bec54088ef039e0744c4b892e8bcf2adc2d78a8125321aa433b876d0df623bc39181cf03a2237c4988025294e5eb44cb861d151516be2da819b15020dbc1b98ab512de179ca3a8ac10b5e2a0c4808ad52532617c564490186da0dc4a4a45af83360dbc1b985e728ea2b0429885b512de249c5409019156a0d0c1b88903120a2b2494c88f115aa207c4808add0eea16bc452988d153124160cd8ab50b6a25bc481836f06e6179ca3a8ac10a62249c54090190686134c4a18ad515321ddc4ac490389ba5134c2a45e78b6a066c4b78ab50bce2b542698905150661540cd85b512de179c56a84d315922a041a18ab5124e27fc4818a99120a2a0c1f2901906da0dc49e7887f10ee18fc560849f27de29aa2d7c3430eea16ba482c19b0b6a25bc2f381d715a9240e297901906de0dc41b9985b27d2269456e89030eea229443c863f2f622b022f3c19b13fe16d44b789271502406455a834306de0dc4296877712be2b240af84df1462223c43d88a1192e12f430585e7087a2a622f3c44f0bce137c518888f10f6224c468890506c60db41b793cf0c3a186421589a5004a0b7c31b867b08e24a248d9495f95021ddc296819b0b6a25bc4939019068651344a184dd1532256629f888f11362284415861d134a5fdc0124943833616d44b7837106e615d43ac836f087924a616f921e924f0dc41b986f70e0615d456449038c3a184c54c93e915b916d684c85b490b7204ca44825f056516d60cd85b50df628fc54145b58336216c2da490189462b041b6836f27d212ac54c8a6b06ee0e548d6485b90b614142808ab490b72a0c2818a728b6b066c540836f06e628fc5418a730eda19dc39188df11d24b044158ca1004a288c4c2825504ae249c53f986530ce4a94523819b15022a0c5398a750eda19dc298966683372a040cd938d10da13742da885b04b2095451181c905d24cac5278acd0b7e5a2242dc5b5033621b426e837324624e3454089650eee14fc449889511a222ec42d825912d121f623a98a890b7251c2df86d1254e0ba480f45b5833621b426e837324625f649c68a810b6a25944aa895d12121ddc0e79371113620ac4a3885b12860b9c775485b865e5fdc51145b583365f6443684dd271a2a042da885b14f61ddc0e5931b11224aecb2689b7065e624242dc19b271a2a0442d877930de286a42dc19b10da1374b898155271a216c51181c910fa03d48b894ef126921f62da819b2e2605549c68339150215bc2af869d10fa271c8dd891290fb0b94abc963f1269216e2da819b002e0dcc918886d09ba5c4c0aa938d150215bc014855f065e1a7408c885b126a4ccc489485b86a2009419780952c7e271c4bb8e7904ae27322dac19b2e260554bec938d15022a94539892d0eee46ea19ac6a92c8e23c20cdc19b0f0a49a40cd8fbf0a3e0cd454084dd0b6a216c51f8a7f12aa61bc0e4887d114f128c53a487d8ef223c4be1888490b716d426e819b0a3e0cd45568a7327d22a1c127885b131d16d626e819b0a3e0cd4540836f06e21dd42da889d10fa182c308843d150d2276540836f06e6229a43eca730e0614bc1a1836d114a2284b28881f116a2a1c64b985b131e4aa4a5445b595021dd426e819b0a3e3efc19a87030a5e0d0c1b7837106e616d44aa894710fa2294b28881f12b223c4bd8895e90fb0dbc1b8860b0c2210f44ac45b583360cd4540836d06e24adc2da474b9f8261747eb45b58a3e1c0c29783430b6a1a863ba836f06e6619c45286a90d56291c53a45b5903e48a4a2045af8c22594228fc36d06e2147a19ac19b06da0dc419a851f8a32107219ac36d06e24adc53b419b866a066c12c8ac3150261bc3bb893128fe226c41597f68337066c19a909930de16bc88b888f10f616d49e793e90a3d16d62d78a8106de0dcc539929914ea51d4b7189e28b5f137c2708a728a3f2a0454392991139066e84c833514f6147c540877927d22a3c0cd861d049e266a28fca7b154a139c012899b27d2216c547433595020dbc1b8837314361a8419a8aad159a2b1494c84df1576))))) (q (q (q (ReplayFast.packedGroup 6 0x18fa28fc4b7083a0b744fc44b7a7d2031c253841d07ce093c9a29771096a07443bf82dd13da25ec9d989e6896b031c256841d05ba27d2215c4ad018d109627b964c883b0f9c1dd8a23003e005c20e825500fd10762af986f0ace0f9c1dd85d706da0dbc7a64345924607343bf8547068a225452d87bb30b620b44c043e7818e12b41f380c7003e005c1bc807f14ca10740128a23268a5dc44ef82d9065626d220eca5f05aa0b8c16e89b513be04a4b53934112a50f9e06384ad312e0de49df8a6486f312bc06343638f021a4a1a2c0a927b10ca641693d711d50bb6b689480833748d4416411d8682056c3d240dd8cfa0b94b5d40c7947e031c84c80dd12a9031e0638425018e28fc0cd83291409037625a815b018e28fc06e8a7b0aea29ca06ec4a3018e28fc1b783730a3e29d406e811d14de12acc528a58823b031c28f8a3f01ba4fa453f811d0956296208eca8106e60eec2de85d323fd037651f8a73244e12d2063c2ed06e60dc40cd8a1527422b2406383451582112408e8ad506f20dbcc5280dc868b0bb408e84a315a90bb61b8836d05da137406384e9083a12d2176c56f0abe1a5c0638a810cee0bb476285e706f20d14215876d0a66128c1f386f90e460d8c46f88a10d5262721f3c37903360f9c1ca80dc87cf0dc41b9987a86c70bb4251856f0abe1a5c0638a810cee3b142f38379068a10ac3b68533147e1c8c46f88e910562284354836314ea0b5417981d7144659744a343638946031c2b7855f0d2e28fc0cd8a810052005c35186a92702283453a826d03ae26a408c894701fe41621a2c36f23cd0bb60638a810cee1db408e83790a66066c1b883731422621c52793a115861be439188e511be2344c4296410c3a266c1748024823b0d8c1f382ed023a0bbc25b411d86de0dcc1f394751502031c1a284f51462224c468811d0eee14f42b7855f0d2e0db436485ad0962472490183e108e6051c82c42ed85da00941b7837307ce51d41b18a81018e0d1427a8a311126234408e8777137e0ba48fc42ed950216bc17482ec8b5f0bb4063834509ea55ea176c3e706c62a04063834509ea28c444988d1144616bcb2089a905da12da2d7c3e706c62a04063834509ea28c444988d1023a1ddc2b7855f0d2e0b5425b86c9268a146e10d9122896f0dbc1b9947503362a0435186a913522834136938087cf2a04063834509ea28c444988d103360f9c25b89d887cf2a04063834509ea28c444988d107ce12de35582e12c810f9e1b9837127422a04063834509ea28c444888c5023a1ddc4f886f90e450e5e35582db2c810d8e54080c7068a13d45188891118a224c468811d0eee1c8c3a182e72c810d1608e8a81018e0dcc1b8819b142a4e8456484df1462224c46886370ade157c34b836f05c227fca3a96131581047654087770a7a0de429980c703360db41b7837106e619dc33e867b0cde26ec50a901927422b2426f8a311126225c43b86a107ce04744ff834506c611c425b91ad085622921b1c37306e2066c50a93a1018e15bc2af869723fa62a4c538524823b0dcc1b88a1527422b241b1836f28ea09b4560844923be12348b28397023a54d225aca3f03360dc41b98a05274229da218c449085f12340cf938286f30de41b683710842031c2b7855f0d2e28fc0cd8a8106e20dcc5028a8314f64e8433b84f50a4248221bcc3790776031c2b7855f0d2e0db41b7842f27d2174c7a694b1028e21f4ba4442f818e15bc2af869703362a041b883731532281c33b93a124062a2c22484a315110de625180dd818e15bc2af869703362a041b984ab14d621fc2d740c783362a041b88373113a282c55a93a10eda2a7429786f9114e031c543985b27d224144c78aad154a184c92885bd06f1031e06e80c706f312ac52f40c78c2a0dc42af856706de0eec06391dd077a17648f740c78c2a2a0455a876d06e60dc40cd8a0b27422a7437c80dd114e14bc44e8a3f14e623f42b7855f0d2e0d8c1b783e7114619d4336843123be12d48f0851b12ba0de430886190c3a10bc55687d911de263c129882f125a0dfcab28035018d0de6453837306e2066c50593a1153a1be42978a810eda2274452887910c257ec1bc48a386de479c21583bd1145185606e836d06de46b42558a5f08630e541bcc4a3153503761b8836d120246dc4808a81156a0dcc1b8819b14164e8454e8aa509c628c4447887b26aa1be425c80dd0a5e1db444e88a71142186430a88fd147e0d8c48486750cda1f643ea882f10d60de42188458921315bc2af86970bcd24065528a81156a0dcc1b8819b14164e8454e84e3146214bc3b6888f0df2227445388a10c3a263c30c86150ade157c34b836f085624048f3802503a22a043b68a3f11fa0d8c33a866d0fb220bc1bc837f006a60da480c36d06de46b2477c6750cda4dda453c341068e61c243fca610892280a350c36d06e20dcc8db847123d9179e1b891f28b6b19dc90445af8cee480a2bac19b15024ccc19383391359134e8ed8fd5237e103c7e54407a3e6101c907419b947e2a042d7876d0df615bc2af819b0d2e0d0c1b783730aea16d426985e714e629dc33b852f114e51d453a86a924265f3443f881f0a92234435088a50d9229fc30585ad0c91229e2f38a730b5e15d42da8a8109a629dc4f186ab1252229a2f3c575120216d62ba85af1502) (ReplayFast.packedGroup 6 0x208440988290fa220944038001064e25f40ac8719267e1eaca0e830b052e0a6c18486f70e8a17b42c380830c7608d44cc924d09f622a430396d48f571ca44bf8973039226743be88e906ae20a43e8933f04c225e40f781ed09ba00043d5812926260b4a31dc72912fe25cc0e4899d0efa23a41ab88290fa24cfc26e80010f561e1439c40018e52268c452893d000217a64b985e9132a02ac19f45e98e5225fc0e4887d1046231441487d1104a203447481ed02b613c437c887f1fa206044d0828d2ee2129c4bc944b132100064d1872912fe229449e81c911de238441388bb1042204c41487d1104a234414087ab133a1df447b81e303da0c844be815929124fcc47e82ef05fa5f5c4bc89a10b7e099413386ab0d9619dc33a85e90002183c1008e69294d00063ea87d70f8a1fd411a8001010604240be45e98bd217d431d48fd8e5225fc0e488e110521f440f782b301ea1c9c99f48ef914a24f44d187ab03de0b54159832112fa056407a872912fe07244c5850329e1229645288e9066e25ca474c72912fe07b417282d713425dc44bc48a5914a208c462899d13460cdc4b9872912fe0c944be877d11d2260c2ff961b131523a64b981d71332227437d92f5114f13d44c548a58e5225fc9ea899c913b19fc4c547ab8f5622744528337127922963d589a30cd61ca44bf88a5132a228c43f48a58e5225fc4ce87ab134619ac3be80ab12fa1bec39398a0914723a44158ca0913b15c42b0869e90ff13c4c3b487d8e5225fc0f781ed11c20b5416b931f12f11eae394897f133a0cf449e81c9064e0ce44be89730f5626649e188290fa221b6212898a8f5725cc394897f039219ac394897f05c65b1c25689a08f4b13ec99547298e520c6c4be833304ae0cc412a89a3133a24f448586fb0ede05640e3851d13151ca61958972815705c405547278a06262a387c50113151a862b085712f965eea349c2ff05f21a6a31fc779291518de00b81d90226524406945ab8b7e16aa312c7290e761c9a30cc0172e9a4ba20cdc19b2901185613983168bcf18bcb3c45d3807e1614a6745ab83a215be308801e8acf1b5c37187688abf3be4c20928e896f11e4239919a896b1894bf0442b8d6616aa20ec1ad036a06521f3c04500fd0de63b9937506a90dce3bf948a86e3005c387871324490dbe31187890de619221b6c5972b950d1601a928085f713ac28184f71bcd031e0e581c9038e2c9a055c1ef0e2a0c5a014c1cb09f602549c4402589b613543848528803f1df4a894017802e0de40638693018e12b400f8017151e00a44e383e7018e0dbc25382fd15720e548c2401faf5a005c1bc80c70d260094c2d80ab003e1df400b83e7085624d454781cd1d465b5a012c01f06a25064055401f94460cac00b80290856271a00bc379015618cc1f380c7003e157c2b38017068a10740128a230bae01fc9a2836d05f65bba1b6c41d004a0d141bc8029015626d448989770b825fd21a2c41d312d00a601483450c320f9c063836d06de051c0a896170dce52821a2c3e7018e0db41b7806b1e9a1bcc2e983bf22f100a606384b5068a12dc257856f050200a41b98371274209f425984dd01560f9c0638a61140610ac53295ff11262034b37934313bd12de25a80c7095e29845318a5f08920f9c063801f0ace0dcc8c886f302a20bdc250c20f28510d1625a84a1068912d625380c689430dcc1b8886d289a4e842b782810abe1a7c00b8029023209f4b054345818e1eac257837314c2298c52c8a5f0892139c8fe425ba82e3bda129c3c122e902ae1bc84b5068a185400f84b7002e096c055863706de4ca4129842b094210744fa44a18bce07e425045e7883a266a250c41d13360f9c0638a8f27221fe4406947d30b102ae1f380c706de277c491932904a6296c4c080ab0c3a07e411f87f925822034410947d110629842508a6484b7288c2f3825b1245179e5118025003e159c10780c706da005c1b7825b122e01fc48685e703f21bcc7918f27077a3c8225ac56707ce031c2af836d06de0de453385d7096a288c17f9616868b0de40608615003e12dc00b807f068a18644ef4345802e007c060807f0c2a12dc2b3820f07ce18fc53383451e3e07e41278980868b005c00f80c100fe159c10780c70ade00a43758345004a288c4c082fb03f209ec4da8f2b1e020a2c78e43458182031c1a28693895a299231fc615002e007c060863780fe18661f380c706da0dbc7a686f31e85185606384af003e12dc2b3820f0c2a18dc31f8619018e0db41b986eb0de60524a0b463f94be01c44964619818e12b425783e70c32299420e8025130207e4883461987ce01c430c8935125a07e448680252af61374513463793be01c448b461584b2031c257801f096e159c107855f06da0dbc53385d713f218540fc824d133d18661f3836d06de44141df91028c2b586488e83c12225179e1f38f428ba70f9c1b791848b5f3d041de8f488a3f0efc1e19188896f031cbb884b7096a61ac06344b7804a4d1225ac0c7095a2b3420ed5b707cf16bc1f380c730d2147a1f3c41d096e0d442d7825d2f5a16bc25a83e7083a0744b00889511761df425b89031ebd16be2af84b70ace0f9c1dd85d7003e0db400b836f0b5d12d625b80c707ce0eec00f855f06da159c00b836f0bae12d4bb893450b5f0934bf545758d5e)) (q (ReplayFast.packedGroup 6 0x7b40f780ab05aa04a4bb882d314961a8c2df8d850da115b6011835b126e28ec0f681ef01560b54000823904ba2474094977105a61a8c3a7875f0a87292c3bb81cf0c9216b436888d7112e15b42a149378156008c1ad82d5000208e449b825d120a24cc9de877f104a23440f681ef02525dc416989390d461d3c3af96650c9124161ad8001047209740f681ef05aa15842b481cd06a6209441488d1112e2594094977105a61a8c3a787570ebe19242ec85ad0efe15c4368911709ba241439c8aaf09ea2b7a14bc623052d259616a81cd03da07bc094977105a62b3c351874f0ebe19242d6968892c3085c905495fa4be0cfa49bc25903da02ac01182d52ee212869df8acb159e4f541b9c5bf219102ae011835b05aa00040fc89db015609644fb93d5104e22ec000801d0ad224dc2d685c113ba01f425040ab80460d6c00081f913b6269c18082d50472245412e81cd06a620a441187d1118a02ac192833d13ae27f44af89e126f20dca4afc6fb0ee650844f989e90cfe13d439140ab93b624540e689a7128a27a499b89ef0156275c2128373895a27ca011c00103f218ec4d38023122a0dcc17189db0662095c18d8333128a27dc4eb89fd038e1dbc0ac86fb0a3a27a24aec4fd29f10dce31d800103f2008c4d381ed06e65bcc480800103f225144d38027002a04644f480ff2072085c7f94901800224540538331067a276cc4489fc86e715842b48373095612b42ec43738b5a00040fc89f306e6276c198825706360ccc4a289010a8a27f21b9c00103f227cc48a80a706e64292011c00103f218ec4d3825904aa27dc4ed86130efa0b8c1aa88271176008c42f4959add23c6c78149578436422a484c9090841255601d8f9a92a7399472c821b1c89251e87782172271250e7d282171f7124fe0db9874922f072c48b493d8ee65d92212c1cb084916ae17485aa92771dcca5149378c26620a49ac6ab2a4924c63ba965e925f1024bce492d83a24a72495c1cd296922de05488b68c2b05a430a49298efe5ad2332c6652fe1033e07680ce924f1c24b1449258b0a4f7a491c2f3303105ae0b596bc92331dfcba340b9802e08e400080b8922f1dc4a18491385ca5a72486c76d2bed242e28097269213109c28a8400920f43c410a8f2e920b1744a134373842a0dca481c0b324a524060008a0f1232284c7f289d691fb08e412e48f78c76276a477c2392aa523a64a684fd1475228e4fe88e911462512474c94513ae21fc05589ee914f09642b08569114d23063a889fc914f175425485d6913b12ac534487d8076532243ac50d11c521b616a83528feb16fc320475185de18ee0f781ed263d15b651584f509ee294c19e894c804716b432040018002093c011440d9f4e5cb47cb42978f125df2011c297000217a431d886d00462a3456587511266092c51d81cd10ea5c544b185ff067a2b4a011c24d0ada17a401183fd0bd2092c3fa89371522290c054932b0efe329c43e840d23e11fd63bd889d123a1fd42ff8a53067a0c9c4a68a01114b05648dd47f583da435c89082130fe922760f6932b277a209c45d887d21ae448410b863c90fb102c20b8fce90db18ec14b80010bd207b453c8a6d14fa18443bd824d124a073c1258a1f2eca20a441387bd11764b849e6886d0c81217e42f81ed2e7e07b4b9d485f83da16b4b9f821b044241ca3d5c0a9291518ee000824b0c751c9e84b90a5050a3fea31dc2970f5618ec5658a4312ce4cac27b8aa88c771eac3a882970c7624cc48e8907265613dc495463b8ea21eac14b80010bd207b43938a25129a28ec30880c710be4dbcaa288950b5a1eec31d485f89ee28aa393c7ab000217a43be976510fa255c39384dd10bd21f614b80010bd221d4546932b09ee2a1243ac77d2eca209c45d88290f7a07340f6861125c24f349da886d843a41ca3fac1cf042a085c31e88bf11821ef441592e1243e28923d5c0010bd215c42b080230ada0cf419b87ab0802108c26e81930d3e07bc3fa932b2c1626c23fac29703de582c4e147ab8ea20cdc19e8297000217a428a87ab0fea28ec54689330efa217cbb247f58ac215c434f886d10ea24ec52987f5152d21d627a932b136219fc904486d945624ac54287f590be4ef23d5c2971596290c56d932b09ea2aa23a8c24d00011ca688791a5042e42b2393c2972656258a14bc001049a0a5a387c1cd2dad194617485bf003d18eeb7392e0852f0004255824f0ac215a42eb81ed2852007400a82968bdb295cb7c8ed28bd302f43178750861321d44784297895601fa000c72912fe0a5c49e81c90002268c193833912fa25cc474835310521f44184886d13310c2600089a306124f1c4c14001852e1c642f4832112fa1bec49e81590e5225fc3b98001061207243198ca11052208441187d11026231418687270ca24fac95597bd2b610c26000825906121ca44bf8297127a242c04a85ed13461dcc2f483212dba25f22f4c9a3127a1ca42f445ed8e5225fc14b893d03920c9c19c897d12e61944474977a86130a5c387893c852f00041848999052e1374a1a4309852e0cf445389a2852f0c944be8001067a0cdc4d18973052e096448542978df61ca44bf8773039a21f441188c5113a1c8a000c297127a0cf4000429780020ce44b9829701fe262a14bc72912fe25cc0e4899d0efa23a41ab88271176) (q (ReplayFast.packedGroup 6 0xd541bc88212eae180208fc4a1056a00741ad854306020c8419b833905020b54011800103c607b42b6863b14562abc5598a0911fe256c3bc83550d5619d433686fb104a208415d880d2582204c06c82bd27e6068c08f822f046208fc30d87d50f8a1e84a7180371f1118ee2b6801d06b6128415a854306020cdc19c82d5004611ec31d86ab0cee25b4529934103925a2456985c3113918ee52587f72af62094567880d28fa128c55e456d803a0d6c25082b50a860c04156833705020b5401181ed202a3fbc7bd90070bca4db43ed87dd249a22aca63951f0ada18ec525896b2c861fda31dc28126da1f74455857f066e0ce400e835b000219dc300896d14a6184c4b2456d94562abc4ad87792c860d522a1c4a1003a0d6c16a80230c76150c2b682fd136225040e4875106a5150e31d801d06b60b5401182fd0a86009c0f68015023226c44a09015202e3fbc7bd900703924db41a987db0fba20a492688ab0fa2531ca8f933e8a87009c00a82810232150a31dc4a1003a008c19e833710be15b431d485f86b60b544d889d10ee60d543a8c825101a51f425389bc8c770074250833d064a0d6c01181ef03da12b442f87510c7641e487f828b225d1d460f781ed14a628043a88a2a90bf07bc0f68aa1141e2b4c3a8c2610cfe440231dc0230a86064c250833d02ea00040f781ed11062094403880d2cc61d4431d871d094e2afa3a8c4a1003a0b5401181ed20f63eac75390f5225207c420b9518894300741ad82d50046009c00a84a105ee0bf44ed89a70ea215b42a189e902320c9419e89d713fa12b437d867f13e613d41bc47518942007417e82f7134e008c0f6875110be3fbc4f486a101fe0cf44a2485f8942007437482fd05ee269c01181ef03da228c14490fd0446217c19e894501fe27a2451c7510942007437482f7004607b4809822310be0cf439b894513d212b480884f713e5217e250801d0cd60d6c17b89db05fa0b54011800113fa1dcc1aa882125824e444f2885f120209649e489f70b82277242fc9db067e0c0c45147518ae2009c2b080152a0918ee87d828b20e915b60f781ed0ada41ec14491008adb07bc0f682952b8d150e0f781ed2bda3fba250c63b13f60004011801d05aa0d6c52587f710424b049c88a950a8609642b681df0941150e0f681ef02520b4c3a787510002008c00e82d506b6292c3fb882125824e4454a823904ba24e42a192ea8fef4f541a98ad7039a096449c463b803a0d6c01181ed0c760c041408339055a0abc4fe88a710be243c83d867713d118ee31d87510fed217e0f781ed1f123e8c7bd885f1f55229e0f781ed20f243fc80a912f10bf03641c3864f1c291fde00e835b000208e412e81ed03de04a4169874f0ebe19240f681ef003a0d6c09482d30d460b542b085690b5a17642558543123a56f44994543803a0d6c000823904ba15842b485d9095607b40f7812905a60b54482875f0e9e1a8c2a18a3a8c7707b412c97d7285215b60a8801d803a008c0f6856d20d6229c3fb885f05d223dc195863b134d217e321875113f51fde00e802303da15b483588a705ce18ec4fd456d8046007442f856d0fee229e16c82e105ba190c1958a4a90bf007412c97d710bd15b631d801d004615c40f7856103da27ec2b6825706560ccc4fb97d7134e1a642df90fd05160b9c8d3456d8002245400e89fb004608e42b881ef0ac207b44ed825d05d207341a9877921ee3e9488792c3104a243c3a3860b11a20a0414591110d961a642d682f18f06192200ec023000208e40f7801d03da0054c3988a711f215b4178821f044225a449b8fa31daa259c7d44969800208e40f7801d03da005487f8f292256259e141807f134e1744460c32b04b915b612a89db05c6269c4608337128a12b49d789f285e3008c000823903da24544b389db04ba0b8c4d388c1066e0c84178856d13ba01c4780496783da07bc01190690ae2009c2b080150656269c14282871fde541483d4937804615c40f780270ac207b400a890f05220a3c14191012a0a4022487c5830072269c9b68339066e0cac19087e10fba27f44a289db13ae1ecc4558ca11042204c9f9890f01820964a8185ff13ed243e0008239122a097404a86332505229e01181ed114e441a474c7ad0f6649343f08936914f259c16c82dd121e09544d88339066e294c42f8255129a000412c8a430c2616b445388e92a8a28ea487c90f065624724b3c0c111f207b4b76801d002a12bc03f4937a98e09849b648f980461fde0f6910681571fdc953402380460c8400081f9004602ac460c339118102ae0558937004600040fc8259066e0bc6319828103c61d4425588f9128a275c48a93f913e502ae49b8023000208e4195825d05e20bf4beb807d01550bc6000823900460cac12e8337067207e42b0856912ce175445382f113e6276c4fe93af1289259e000823900460cac12e893703da01f48cf49658b7e4ed249bc023000207e449b875113ba27dc19b832b0c2617044a293b513b524de2b085690ada02ac49b85d885e307bc0f682f130e524de011856d03da0bf4b78456d803a005412c807e815707b4a144023800208e4011835b015615b449b825d0f1e07bc2b081ed0ad204a4bb884ab05a6176422d49378ada07b401188a702a250a22b6c02306b624dc51d856d04b2290c3bd80010c26) (ReplayFast.packedGroup 6 0x1a72016c02d029238e402a8ecb052a394a02ac02d0362550c75c402d805a015474c8e47052a38cc14087610a5639dc0df868105a25144181840a8d0300b473781b11d72015474c8e47052a38cc0c9852b1cee03942c386810a6e14e48608e8f050207dc2cf8e610faa08e470c8e93007256c43f9883729ae051c7418e0108e20efc1be440b805a39bc2958e7700aa3a6472382951c661a0429b853921823a3ca6b8e831d26102c70c47d5acea0832340c02d00aa3a6472382952b110156016897f1d7a015410b8e468a571a04295802d0512391a295c68101ea097c0d88eb92a8614aa340ce391ca60a2c0d88eb92b023b2a205c47125d900b6016840b1d7a086c02a440b805a0b5429d897b005b0a044be896d01ca00b402181b130563ae2016c97d12da0394173828103623ae43408df90432064c0d88eb90a6a14dc292852302321c64201802d008e1f5420546818522087c707440ba5e2395472f8e49081611c4340496d92da25bc740497f92f614ea4bec97d1cbe0a4c716497d851e0a4471e497b8362560475c4979851a44924bbc7fd04d125ce15b826892df0a44721496d850e0a0c72f495b8b3e175a3eace3f1bf20efc72444698b0e0a2cb7e440b8c9619342348e5483730ba4a8641b18362102c26e8426836306e4a5d87d507b201540fb875b037252ec0d887d507b206fc2c7895b02a656ac0dc81b1037e054c157805503ee1d841698e0292b706e425787d5a976163c0df85350a7206c492484b1008e1bac0a9475b8292467a0dcc7530eb6137439c81b912b61f54aaf495b8a6a14dc17d895b09be13a45f1495b8a6e14d417d8bdf09ea2f723eac1b90a6a14dc3ea9081179d1f5629a85372b2514ee0df81b10dce4c941ef81528577192c326864f260239fa0dcc1b9066e0aea0dcc4dd036206e40ca42bb867a4bc415d87d509d214ec29a895b19520cc44b681491d1d25b629a82e31aa91f5629d82bb09ba14d40d881b90a6e0cdc198833d032a327c6a482e30a6e14d464f8de70cfe1f5407a81491d321b9cac447d58d36052474c453b857614dc27a84df277e0cf41988d4e857714d429c85370a760aec6e78db31b8a0c9419b8331067a33e46488d371baa0744a528cd105c61f546e9977105ee07dc7308395095e35ca3eac1d10d521f5215dc4dd0a6a06c40dc896d12de0cf419283370662065467f8c991a7e0b8c69f85391b9a32643bf870303a20aec66b81bf0ec2487c4108813252e097c0a482ce92df0cf46ed496d89ba14d40d881b909c60cdc1988195192634e417181491d15256e29a85390a6e378c6f384491bb5102e4ad833d08150aee35782d704c20aec1ab496b8d521dd4c4549699a3e138c693440b881614d429b896792ce36946d684e91b35259e4b384f509be369a4b3cda109c63662295c52b1c7a38b41458e2e8a5714ac74082891cbd256e205853712b625964b284f72dbd25965df84df1775102e4b28ec308163aba4b2d55912ca3a9420b8e1c92cb10442098e2692b714d429b895b179e2f042738bdc92b714d429b95711216366a4a9c34b0a6a1e1438587f6929b0b4416982ef04f925261c58389001e15641da49458cfe140c39149418a1e4d2a49cd34712a524de473881f11ca21dc21849338d5e4cba48ed09d052a40b248ac2932999243e06d847308b12416150827a92030edc7a648ff852a408247dc7092bbd23e63d694c88fa71dec32045cf838e14143e945c98a2a059c0ea406780ce565a220c5cf0b92078a059c1df01660f54b4740b38166077c22097e5087d23de04a8b1091e713e496d456d8ada06520eac1d5032923a61f1946a914f02ec01548a3abb64964034489d82b6072cbfd4843839e4df21cec8430739220e189833e89db13b4308974a90df5b0c03495f88c6f043c31b485fa736416a3fbc5a11bd111fe367847f10de233a184c3090ae91f5617296c511c1005e00b982c8e23005c388416f802e05ba3d8c01728251d9600b974c8ea3005cbbc473d802e4ee2383c0172f151a8600b8764824b005c0924689802e3a6a33ac01711e518ee00b948c8c53005ca474601802e52422b9c017190915c600b86288adb005ca194543802e498a250c01726410c1e00b92d6857b005c94942b9802e1c1a11fc017246500ae00b802a83c7005c2b9411f8b7a5272011cf8d1f410076917871d0f621ed445988b10d12154c7e9401583da008c00e82d506b6128415a811f055e0c0436c86e51cce078c3508e65000215c40f780270ac207b400a8719064e1cb439b95050ed2404480a8fef20123dec803860b082e17944748039273a540c13092c31401078e15781e3047e1a8419389ab01fe282211fc6a1064e0cf44a441e383da399c37286d9055e0b54732800103de078c11f86a10e320cf4396894112b61da413081010c163e8c87f9069301e43b49619760847f253419e86a083c70c0c7328175067e1cb43b484ad0c16078c4d880ff1455078e00081c906a620944148821101a225c960823f03460ae415e82610e7a26e498d89c2823f128415a801d06b60b5401181ef03da150c180828106720ab408f907b22023eac8978e6b21ea405c01e936d01b2160c2f287db0fc21f7492687c51156531c0818267060e05ec0f18a4b06f22b7a0f1c00103c61aac2b688fb14a61f643b6861b2c9115b600083470ef2)))) (q (q (ReplayFast.packedGroup 6 0x2aeeb9a91929287250c7c74ab98696070a536c26f025914e64c0853901ca29b2548d22d15212ade3aa87670c912ad626f8bde88b71d3c22d4ab3a9761bd2557d0711e191a5e2ac85650d2d2ab620084c9084d2aa6045816f08012a968f291c7077a482a48ac03112292a8698a8268953b0ba46b844cb8996149254dc1f9197d2a66b7a8d68952f3204abd8c5886db0d9c1b64a9598e24cac62b4a9398b24efc640438d841608242ac838c9523190c174981e951f35946b58ba909fa2a366b2932b1a0d2a2e2cd86c2886b33346d18c1f086a3652544cd9b2af6346a543cd072b6e3592434c86913e327c41489058850f0a1c1499026950b284c1674a8394264e0253cc3df137d1e1e8e48787207d126e985975d14f106f624d82ba835f06bc0de815294cb192c9574615a65a00ac532861495034c8ca424a7f8eea1b4253ec7770eda37ba53dd02520460efc0c34a798b3e25b2092c11702490c4e18984cb308d29de27e96b6921f40cc8c8919922f249c49c3890e94eb4d2437a86b7042129ce38a95dc94df25fc97c43f387e6494a536c5c90e2d29ae00483b694d3008405f4a6780ca0822532c75706220b4a033c0670809289e3978a2694c71d5c18882ce94c342bc848828d1fe5297e00483b294b71e043b04625918a189252cc2ef2701295e29a820e94a70b1415d4a4f88f2266a35ec99b08fa475235cc6b90d7a078a014c1a10051292e0cf8a30948f0f0c1e091af236a11b48d84a4389d23522389ccef1986362c9d88d88862f137c27a8d4e84eb09d418b871303c528fe1a787f7259128362b18a0c947711cc23e8fe0946f25fc516c0eb25f128ae7bf8f8708e23e0a513c7350575289629498310841288e511847908f6460a511d17d08fa468a50fc477206d286e3fb83b4942b28548228efb077e412a50aca1507860ef47784a159dde0f0481e4a138d7e1aec0f14a118e2205bc26c4a0f8be60aea506c56b0d851b6636c86e50575282e811818707864252504c6df0de20aea503c497057528160d681bb1372054a501c1370286070a500c5a715a1009601285228f63083c3d8823f038527fe3ab874d0de921a64f88ffa8ea3074c43443078ea20c1a4fec14b0272070a4fdc13b029a070a245c7b103851226072802a833f224c447887710f612242458743033e12f24fcc58f306527de30893b493eb1c444f242df85be190a085c10b0fc127ce18192d2821700dc3e287b3021527c6147829321b127be01c98248ea7022c0448752938f1aac4e349edaa065c343d649eb8a7209ea4f4c1e503ce41ca4f3c6452cc127962f9840093c7134449f4987aee226f42ec859b130d278637482af1c05277eb98835693bb1c4426c437186960dc415d49db810a25ea3e1c0370f8629724ecc9d9051e0a0c81349d9a0660a248a949d7a1a605ec7cb49d19f4e084c7db416d82da05a401549cd81160ffa096c12d01e5271e0fc82e124c1270e30080d2937f06b49e949bd869a04a40e149bb8eee073c03898369373044408b80b8936f076405881c2936b5ea4baa49b185de5a9a4d6c503037d26ae1748cba93531624afa49a7817209224b9c28712e5019603280610385189e0da92c5231a189c22149a581e219a4aa8490f8c9a243a4d1c6eb0ab21a724d0d5f908c9267e2c2935c933b0a34a91499b9336267482f847720812676235846d208d266e821906093331bec96f499781521844a0844d7852a5d0a033c3fd07f617cc26b40098012019a3fbc0090fed15b6004856c8c33002430c45678012159a4cac00915c1264e004984493230024c0a498f8012433a4c5c00924b9230e00488c288670024219462d801218b24c3c009261d26160048fba93070024b6d498180124ab24bfc0092f1125f6004978092df002490a496d8012424a3b4c00927511d86004963481c300240704753801249ca377c00926711b5600494fc8c970024ad6453b80124ba229cc009280514de004946e81d70024075405b8012016a123c009048d14d600492fe8a570024377430780120c1a241c0090da904d60048134857700243b441c38012070a0dfc76d2c5906c6174957a805b002403383b4801300240d884830ea500263a9852b1c7200240a8853b1d9611f42c2803f1d1606c41dd802d037e1d8499286c5299a3ad4aaa8e7d059e0aeca95938f056e399a295c147001106c63a981b100120f7c4b641b18a6a14e4258875306ea00244b781470362111c71c84730a5506c6004896f028e1b1429c8537036211843258e390ea600b49848eca83631d4c01681b11d7214d429b8ecd1c7616149a8803f08fa1c64ac18f7292df1d4c00486e712db3af42bd814712d91d4e750896f00121d4c29a85390ec20f6c25894af02a21bd24bdd36d0072534a4bcc5650aba175a4b7cea1297600260048e0a8907551c75e40099ca6087c7298e8b1c160024241957d12dd120e37982231d7900267458e851c1625e47108ec3080600cc016936d0fc21f143d9848302ea0022241c02d080606c475c85350a6e120caad85250e324e742f18eae8907100c0d88eb90a6a14dc241802d26da1f7445585830c0e39c24bcc1b11d7214d429b8521067a148a4b7c589029225b671c802d2b6a3ad48a795551d961a0473e47d58aba1752340c58512f114ae0168e391d963ad48668ea08817161498840558aca) (ReplayFast.packedGroup 6 0x32ca5c2cb8505d20b745c650fb965a13f45724dad978e61246d650ef892612c2876c77723f6433e3bb86c884eb09d4bea50cd83ba5d72860ca13251d2cbe6838d5f165e35a46b080dd18d516be07289808a3f0edc535801902e5094e129851f0b5d42767b484711ec14266900847320ad424e03892a2a103006c05f899a9fcb1acc7f2507da5f240d281dc1910a511c863b98720a0631e2400a837113013d4e2f2905e944710547a94a1f944640c450f903a84a745fc1298f3ea0eb17947c9507181120ffa836d27906f541ae06d8030a0d345fc79f8223213d418647582190199417e2c1951d24f53bb67a582951dd9412e4bf8460a08f25f4bdb5043801e0eda81ecd1105d2362281cc58325053f5600d8fd4a05b0ac497350258a6a36127f6c0691fd940863c7939e9f4b3e948a9501f808e038280cc59d14d5405e66b8d1505ce315a7dcced71f72088c7c75011a212085485349e393c6070a804c44301764cb27f9c58d262d3fc650982d09fdb57e41d895a10b4a0b427f0c62f1fc13f9635a83b69fc302f41244fd5803205cc03242cd94260b327e7d64f249d3eee11c924e93432684a6d468b887a4964b8e4685808e58222a8c68b0aa21a127d8d1951e86088c8524fa5a3320a2c8524e3f8c2638fa7d1d711215d3e361098ee69f0f01949964f83831201927bfc99b04f93dce6408c8310862c127afd6d706ae3d26b468dec956b0bec27a8ab49e8f3a7470884151d7d3af67f88ebd05120a548994f41867e29cc29249e5884e108426389e49e5334542df8d129d8b3b141db4f279ab2138c6a54f239a2e34442718d0e9e4335d4abd8d0a9e3f43442398ffa92c325848904f1dadfe5bda78dd1c327b6434a786cfed1f623e7a485c90b179d3c068e4828b22b53bc6868847121b13bae8069055042e3fea76ad6950c913b363bd876f1bb53b2e73c927a9d8b4b943fb4191832206340e142758e5a192a0b4c16904e93b0e2ac93569c0309f4b298980933703a4700473da34e0a2c8ab46bd8d7a266c23d873c8f171e2c3c2869a9d7b41f48474eb9861e063419f4de9a07242ac144915687f3283c1fc469f8e5a1a7a55cd5af0ad6602a4f1c9e31bd103b607680e9157209e2737c6430b8616fc6394daf9b5e39ba75aca0f07fd3abe85a97dd1f2d3a9e3c086f49d4b594c4be4a0f8be2283a751c525084d3a864f2959d0ec1007623d801c9d3717c42f98a089d3313042314e93a14a38748bc91992bd240ca741d1c51d0647ba747d0a329da18ac481462d8c5a57141234e8b8ec2295a73cc0411cf13a162e185c11aad3a0e2048fda9d03605c15d46bf8d7e312a73fc5630ab6175a73ec4f709ea2eda561c03b158539e601c803d1efd0db62f2836c8fab15943ea4e778b82170c5f24e718d12110a737cd690b7e359a735cbc30b7e2f12734d2e50a6922f645e9247010d0dc63c48370922b11d448a489d89ca2272733c5032c4d2536094894c926f13a449b411d839204722aac4150aa937f627d8dfc9cc3160c3034e5f815a034a2e9c47d0ba5047e3ba811e9c731df471c4da78cce369a53ec77514f9121632f8484936f0d3c4db49b1825226c24a0c785128139663bb931a9cab0104a3d4e5387ae5f020b5c70d02d53926260841b0ab60ffc010855d08cd14d60fb85349c8f169c15d404f838e53ba018c031009d391601a916e823b14bc08e45558bca618a229c55508a5390e3ba94768e3f1dd438f4e3f89f6551271ec76d300d38ee1b493629c7317049d34e33980607e465a4e2f9a4a349c33b8d1a9c5b13fc5f14e27978e37f45e741b9837232dc1708d3c9c43004c3b44e1d90d2528270cd179206611f48cc4aad955a1082067c0cf056538563f282289c1f355469084ff1a71333e69384fd172d2a1654281ed05952a0654085d8949f293c66b82e71a49293e66b8c588e7b11bc52791ce85bf592c39e42db9c1e0b6c62282df18b10b6e16d8ccf2c7a349216dc2e505b632d2707cdab19020b946904e0ba32e45e420891929c0303b40e14dff94ba502c9424b85974a0b845c24dfd8a0214146ed4b87970e2ed26fcc76d0cf21b2a4edc40f13b52e4627a8d26970f2e445db93b1170d37de35486d08d7b475435e91cb13352f1e29e9471178d37be19b83009bd303ac4c84bc7afa613d427b8bc69bcf13e427d8ba69bc71dc4af893709ba713e42798d3e9b9b0ef48d046b98d720aea6d9c7650a550c8eaf281d900ca26dc106427f85660c8c13f4da7862209e26d2c2810601365604583fa9b0b01941064d738b9a078a6b8c3110542260267fc97d284d33e6aed83e099af0b8c174864299a3428cbf69616999b1aa43bc95d306a932fe3bc83549977045c088802a992f020c4bd4c8581d6119a5dfce65177e08641098df6983f084c727463b937a022c31d43ab86960eaa5efc80311612efe7328dff042a39125ddd2cd1e7d2c46a6a927a95c35b340a94adf8d8212c256ed49308ca29ca56dc1f7041614d6732853495af1fdc5354a11841a00644fa43ab82da27ea1d4c3a90756284256ad7452e5527360b789cc95a713f45d64ad19e8e468411190a8959f31540ea4acd9a364efc6cd4acb84da2962564c9651b4a366c2758bc092cb60d44b24ac587c21fdcb364a9b9536304a561c03f1ef12b06881909f042e45fa55fc21b044241b255ec2132259)) (q (ReplayFast.packedGroup 6 0x40cc8bc8473232132160ec867519094196bf7927c927f1cc4395893e923b24748b990eb05124192623cc470c854b366cd8d9f2cae346a933d54924cd4b267b390d70446482a962c58f2f4d2a160ec8a670646158c54252c3895a176a81bd17d096e40da831c1f71cca5d74985896c95a3418c56852afabf25dc425840558ab20152956c7092c094aa65d893bf1729294e1218a52a0935a145d04ea598ca4cac6524a1b8962286c35cc6b909393a3e3998ea5281d27661df90488c0353b474785630ad22732137c1ef0c0209bcb4b472793b21c9a94ec0d113f549c69388d88a42f0a4ca845119842644628e8c4c91b293fa677c82491fc25a0a52fcc55257e297a7f1d1d11f8e3fa42088fe2a3a347448eb8413242d474620b841523a14a662ed91f9305116ae2ed8f4d0b554a4e8fc9194a1c34384885495fa926257a93cc57921ce15fc87445798afa15e42bb90eaa4e72fd40838c88a4bb14ac2ed51fba7c63dda71fd1fb2b6e31645f58b751c7e31928fdcbf518c6329492e8b7ca3f347e4adb8e84a19316f48644f29a41a47fc86a88db20a93a167428f28a3f349c48fc91faa4e3170c2df8d86803b15fc00e52638392007a930cf771df60a5478a4eeb9dd64354b19920ca24f083c4d350e1a1c2084c893525d8c264ed28fcc5c11b113ad6b458ba4941b058c8c68a0d1d6945968b28b569c1f2c9459384e3165929de53b967e89a32b6c2688a669ba7405420a8f7a93d7383c6e989eb1a3525a64b484f923f12e467cb8fdf052a3e024f5cb911c1d0d2e1a589eaa3772c04abd8b0c9edb11bc8bd4029805246ea6d8d4611eda36c2928c2af0dd24d62919d19322f211ac8c851f992d213846a74fb1a3f2318a723c20b2e3a4b947234f6da8c22f9c27d8df096672ccc7b64d7184364352668cfb119a23d941108f0e99a3089410f90d499472e842708b9e97c74b2c9c0966887e70fcc6518ca909d2327a55acf6321a6088c90241af98ea06ba0b4c74d1569009e013816894fb1dec9c94a118a7a29f2244c1ef091114e63ae85388c2b0eec668423f847e18523d8c1ed0f61080e146820280cf100c033496b8a6225aa1cec367073918ee0ec863a893707b450841af835e126a55ac7591ae104160828ab517c5418e8318f62a22f183430787d887e7445c64943a78c5e0e9c1f949dd93ba157497d43a7874e472a917d0351f86086c807522da85216a41f052298106532497b8234a44f3b6c1118fdaa44b0284421521da456460a90ccd3d2b6e376290acfc31e3a088c77b51858c5e02f48c252138aca1aecb2751fb9bda56dc6ab402b80f601dc01546b98e9e1ae28fcc1cf160133e667c919e93ab434c9048fd913aa47f27b5c4fb30c13d460e7962a9e8b3d447b54f3f9e963cfc2388f448c731dd431c51f7933609da771c3851ec107060e0876724a50e961d2862b087910fe929843f0c560eda768ced31da20a5477151dda3ba11ec236905087cf01741f351f1836a273421f468b8f521a2a8d9d2592bb646ca8f4cffb21a211d486c51e5a3ba47f423a9052a3bb4164901846f24112776863816713b9476e11191fe9c4359cc71082769427284c18048c9aaa2159446451d5831e062402d50dba1b6487485f85792175278e24a849313c5473e0da84431551473616083110575472e45384429e033c0485a434b869609da1f9c02b114e0fca441c33f0696220a8dfcd770b7e35e26aec5a129d916ae6b28d671ad2341c2d58d5c94bf428452f51b98f0a4d2a1aec35d0f253cde1de8f369107070c44182baa36b40fc82a83c31de9018e03180be9d03072c2a34a699f021024827497fa59603845348118837b25fc0de4de78a923a024b2c035007e3b92485c2bf2a0d139e4b284e71215333e6f38cce9427284c08651b3887e10f405d970293bb4bec863856513b946c62488464a35f12bc18051ab98ba56dc64951a1ab6e342a7c1c1f7041239947c192caa3131dbcb565185862a24fc0e1517faa9e3dda8bac223042e3caa8b8c2171dcd459627e8b5e94fb29f43b8877b1be5229e05b88a6991f48348e483c31ed104360868300988f323c5f98c9522ca311a87ec66521fa2b5c2628982a1cb403c77b82151e3906f698284c3037a43928b7d0b5222a08547a751658eea271a8a9d1c523fe11c4906512186ca0dac8e0431583860c547bf50dba43a161c2be91d89cd339a410650b7a1b6448485b50e592fe4bea599cb3321c942de85b90bea1cb473423691d8a1b7439486d90b89edb48648e8847124213d467b68f5108da3d628a7d10304b9445e64c84e31921328e26f84f519452b2688b96d6921725944858ac8a26716fc31e512d8b7e4a9a273cac909ce14045ee4b9189e62e42521ca431aa92f8e5f184e917b9389e71397d2a25342fc7ac8215223544960779724a0f73c64874821d20f5448623b846b21bd447604a80c8a22f4d9431e511388c2594c8255083810a420a887c03b1f2d1ae63ab875f0ec61ae2076c0ed04f544269a791078f523f82882d34f1df23f82169c69d2b561aec16951039fc21ea492b51019da608947ce45738ae64bf2836d06d0c0543fe2ac85630aca55cc5414ee19dc23d5c20b8ed8a0c7087c11290e09f9731c49df8c569f87418c51dd33b20ba11c482243718c8a0dc2515ca2b14763f0c7e550fd836a070456b4b8da182) (q (ReplayFast.packedGroup 6 0x1f4911840301821c644ac85ed2e16503411fc58324f103ce12c802d095612bc092813d03b201f40598c55136e0f64294872f204a50a2059c0b3084e02cc09e81d9005a01f462a81c3015e02b485089b704b2052425284af0956095447a8015009203cc3ea97db304608fc1579426847f16b416a83bb047e0a0419c8f1b178e27ac6d88ccd1b4508fe16a8301047e0cfc95684e725362a5c35e92cc81e748b4b3640b3827a0764016807d18aa070c05780ad214226dc12c8149094a12bc25580b3084227940248125158a1f54bed97d70c96542c31889c3057603cc1608a8a824b1cd41ae40b3aa861374016807d18aa12ac291852904aa0ce43848735005a12bc1808259027a052416a84a5095601f40ec89bd214202bc56297db3046136c23292b72c162a5a039d31d14fd00b6016863b00e501d674e8e87069a0d2420f8cb306ee5b82039c24d00e6336cbf68147027601e403a80b3095a129c01681d904b203444fd8601002a19d44c1852309ce00548c99053238647848fe8473024a481473f89cd23e21014bc241258442434a059c24d071a128c0398125027601e403a81d901a200540e186751306101c30080b3136a17c48f84407894600b412a8073024a5fb40a382591b2a127430a86a1080e1b8c34b85271896627c9a546a18bb646fc7418c968c2b176c46e8e832dc11276bf685db0c2a3ed45df438d84aa00b4092813b096212749578259002a034433a8b84824b09642ed8073005a076406992cf2d9a09540a9838d002a02b405786a10946049452f8e3f1e9a5cf46b48d071ac236bc66646e384b2176c4518e8e880f176c7e187871b5e101c23e8a68871b076406992cf07191a868de97ed264d01ce1268073005a18ee7328c1f1d0d107e2ed834d069246fc0dc8e90875752bc55941af9c623a5c23a8e8c80e7076403984a719b6034409d80150cea260c0a3802d0c760eaca5786e7035e4b5a1d5c63b03b201cc2538cdb01a204ec00a8675130601e403a83ab13f6051c256802d1dd61a8437194ab18965ca44c293430d6e158c2b291cf04fa107c1b185248dc7005491786d71d46109c3468691084224fc73897328d43357477c922f0dc6159c762872b084d18ee66d80d10276005433a807900ea27ec0a38073095a095401681d904b2330431d94af1cfe1b9c36d81af251e1084213808b239e149435083392c16276c8d5463b81a200542568255005a076474d8941130a18ec21049419282585c2138e6d13b53a6e0a394bb297215642ae8c4b2ee25cfc06789da998312b42538d5d22be53b42ac94b91982109a66dc02d03b23154668899b9f0e5bc2039c255005a076412c807300ea01e409d80d119b6128c9ee8015075619d44c189fb028e176c74d8eeb22e63a3c110821b13361a5c62590729dd752eca5c91e90ab2312c77582212e7d3a6e2ed91bf1fb641548ff833f01b6482c86a828124c93a3e82a91c508e647fa4cdc42708423874286808b1cde0c84159899b02e5336e03980d1027609540168259002a12c433a849d255e2e162ed9293152206e466d8b8511ba13dc9028e6d86721492039c2590bb60954201802d03b203049688c5501a65b3405680af137e0e3425193dd14be39b47a68015024a1a6c71f8ab11e96469c8c1918b0af601ca736c2590bb65e9c191c5590646467a1c6c02d137e02bc05682590bb609540ec8015096204941c692931c7f2a4480b8fed1e990e364df80af015a09642ed81d9008e122493e838c9983289c2924c979b3e0ba468d4c138442087c7aa4bbf9ad2304c6d78d071ace2ea430982e924c525064a091a093b739b417182d9196d250666082dd1a1523766598e850b86170416e8cdc871b467c5df8a6704164c2c2ac97a684e71bcc16a825914be034ca8b8f4d150e4adc74d982283bf0e34a14402d849a00b417b86f302a2076412c8c552a2e2322016c1df005a0abcaa191b90d3500b646e825504b2077c13997b902a20764157954300aa23d4a8b92cf005a16aa139c25502a2093496881df04b20abcaa183010d360d34747842683bf38fc64b8273003b05440ec814901a602b412c84a303be176c0608941259243547ed9055241a3ca44ed801d23de54bc9024941a12a1194794427382a2076406980ad04b2545c64b84a3027a077c94c8e3f04aa23744db8149128209cc73782ef14ce0964979427383b2034c057828104e5250612c8daf237e0ce44a087851cde0fec07f92b707160e2404880132cf629bc82852999cee2ed42df8bb29c7f100c12c85db0292030471f8fdb20aa482c906914721aa020c14a897a9c7f05440a481d9192e034c05782592a2e04f4a12825511ba26dc2ed827305de2326533942884e709642ed83011cde0cfcb058273119250a264bc151192e095409e88dd136e09642ed814905aa03048fc8fdb1eca4154905920d228e43540418295042a25ec71f911f25320bbc1c64c9782a2095412c8c970542392c979c5db2851325e201825502920b5412c85db018247e4b058fdb2416435464b914691bb06d40a888dca34346846ba52f1ad563e92974c465056515862b485610bad4b5e81a8c85a01e084c78e48a384b24f1c8dc91d1256e36ba24ec0d1295a07b403a86751146083c3d485650b4e321424e48a3a95a07b403e81d924fa41944cd863b114546feb8b91bea2e7) (ReplayFast.packedGroup 6 0xe942ac838f084215641d2862b120610f41d7838f075a16742d481c124b2159455788c1256e09743c8814703aa36bcc21834b14de1a7484a8fc3188d2306315843d0b3a0ebc1d68aaf120649644604aaf8f1e3b5254dc4a71df115f62be883b115217049424a8b80ba01fa544c04500fd2a16141916c873f0144a7b839e94d306d48c6843e94bf38d4af58ec6948f3be47f097691fd1286e0f5950e940f0f0c7b04805900a48748d14805900a466c238917c900b48ac236917a869f201446742bd8e9e1d5c3af82bc86930d3c1a489b493b739940fb89c3828e26de0a496f0936b007412e499b933631a419e8b74933f0ccc64c499b86720cdc1958ba6930b00eca1d497b9b3233dc66588171b2d257e00e97b486e31b6c1b8495baff24d224a0cabf158124e612f934291bb00e4a8148038bca4a2c94141ff8c9e07ac0ff87d71006155a464ceaf044260a2451c4ff2d8109c61389212800f001c02582350472083240ac74f05820d2a343c64d0d0d1fde3bc82e92ba90cd61a184eb0e0614bc19a4787814e0fbe3bb807127b102769b687e10f661f6c41d80390bc602141f7939d013a12ccac2473588fa267a392d3232de11b8e37994e88dab1adc753407f803a01fa35fc30128ea4b4cb0642bd8576159ca1682bc8d434e543874675abf2576cb6145798af2160c905463b85b232e21d0c797074118de1c4838b0ab2410a318cfe924ad18a624b8ad68c2b16344ad438d871a0dfa300d2571fc218bc5038ef88b9300b40e145ab93fe1ce22b9d4c92816181a2b0d10b2e72438229cc6110c26309a291c55d0ab237ea26dd2952926517a24ec15b275510be46b8879103e10ba24ad0c90e1d0f961f292ee886b1dbc2ff9774880f3da423e8ef4880b45f49ed90a8875700ecabb9400871b39e4561428d902a3282139c409231d09ae3b9872484b70334050844283bf0aec160899483b30a3413541d58026006c03f41b780b202fa0d7cf45148e2cca0bfc1c7012a05fa092c0651401034e95882231f2903462e08df28163104c78640af8e8e5782056d055241a0a5486a407dae8a412203cc7432c8101d68ee91e4805b1254516401d803a051c056401d805a0cdc016801d036e0754056815100f200b403a85c908060074056815100fa1d543b1817504b2030405784a70dea25e423083ab1cca3a7470888310076026c3da883906fe06bc10996fe815f176c49c4075805a00740db81d5015a054403a8079a5ce1b9c49c4075815a5fb4016801d036e075426e815100fa01e473287670eaa0d343b1834f0692096403a8f47095a129c37a8a9b1c66394c99589b5086902b695f801c80d311dc829401d805a096400e80af0ac201a412c801d015e158401681d92d9a034c62a86d5015a231c2b940af803a00b403e96cd18aa1b54016807d18aa076406980ad2d9a26dc99693c9077605d412c80c107b212bcbeb97db0c6e15cc0ea977f067a0cdc41892231212608c95b8c8722520dec41c87b501363f7a034c6292539007600e80d1003a00b44fd80150c510076016801d022a0e34016801d13620bf4203802c803b101401681d9003a01a4057838c80d30074202802d03b201a4057c113021e4b3cadd89c280d30b5400e8405005a076412c92cf01a65b3456795bb00d202bcb388a5f09ba566c2ac85630b4a550c1ad84a70946124451381251436284c19281690a72004c1c59823256e096a00ec02d03b2034cb6680ad015e007400a8572803b0524202802d159e07640698c55015e02c4b668325003a075c2e481df05ee23220efc02d067a096420384b1024a1b04a3a8e692ea100760168325080a09cc0ec80d318aa02c41c58389002615642ae8d8504fa007417b81de803b00b4567954304b2101cb0684b1003a582c73742739e9a00b40ec80d318aa2b3caa184dd06b60b5405896cd259e101412c849d094e12b417b86f11e4209cc53385c92226439224ec02d03b2034c056833d04b22b3caa192cf080e2ac4bc3849d03ae108448484b1024a1b04507449d805a076412c8acf2a860d6c96785ab1b5e007220fcc7718e617fc635425b84b62a22203c35b1bdd1016257802d080a044c08781d9002a270a202c38d0292129425581d9005a034c19b832506b62b3caa18259024a13740588c552852242c81286652c163ca432185bf1d490e360ec8ae086470b2c35f938084df1fdc1db40b3a37e4a6407f8e6e805b00b403e92bf016503ce7a2821f216d02ce059802d00fa07641378e5f049a034cb668c55015e26fc07983d907060e042448a85233d09be016807d01e6315401683d9016601f40ec80d3137e0c8c9b940f3816600b403e81d9049a31544cd8cf8816700b405983d9027a052416a84af095601f40ec8c55136e4284079826f04aa108c1f1838d03ee299c6c282bf05de0154b058ab524e646ac9df84f716e909be12a826f071b00b4059807d07b250a2137c02d00fa02cc079813d03b231544db83d9094a12ac5338d8505de15642b2839100264be44af84e7156903ce09e81d9005a01f40598c55038602bc4db83d9095603cc1c1841b04aa09bc5339701058a0afc1778a271e8109be016807d0292488c20184ab018209bc14083390a4a12cc4ac85ed2e16540c04187ad12f620ecbc88aae84df00b412a9543029212bc2558301071a09bc7a0438d805a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c408e42e5986630547488c3104ae3014311878f0b86007457b81cd18662fcc17295331042204c41288d12d125a8c36786a30e861aa45fe961d057630ac93e8c350e161c2412f8fbf1cca2ffa748ce91180a0cac60a86330bb630cc2de8bf305ce465460a801d15ee01c40a88f649d23007457b8c1518660ba424a4e8f8c164ed24bdc97b18f52e063b78b809d1b3254ac68ddc9d1719e48d3461d8f061872530c5d90e5a192a47fca6111fe4164144916c91ff0a2c47f4e798b0639e2743c159061539e62bf90ae9ccb4a5c185815917992b0615f8da69287428ca768563016e395c21c89fa928339944a141c1958225040e04e7382a239c6b9f8d719ae2084c110911e9ae335c48394e6d9ce2084c110912a9ccb39b410982211f5127f673289fd1cda1054738d0e7043641e2736cf9d04363e22732c729082a250a4fec21304423ea420a912a91932324b9e4349869227f215ec34905791d4e1a487529cbf0d248ea4601869218020efc34903bd09be1a4826e9cbb0d2480f402d869200b2529c34914a5396e1a491f689a30d242684e4f86924732506c3491419391e1a4925c9c8b0d248c24e418692391a4f1c34913c538861a48e209c7f0d2487e4de78692379a0dec349037938d61a4903a92ff0d244bf45af869216ba719c349209509d61a482749c630d24823451f8692147a715c349204938461a48ec494df0d245374e0786923dfa700c349203137fe1a48fd483230d240c84a2d869228b2507c349141d0fe61a483f89bab0d247454db3869236ca56bc34915ad289e1a48a2694d70d245354a038692280a4fdc34913f5295e1a48a568db30d2436c4a0986922822533c34914cd1d461a48750860f0d241834065869201923d8c3490f6100261a480088adb0d242b64619869218622b3c3490acd26561a4899493270d244c94991869226424c5c3491315230e1a488c288670d2421949838692260a4c0c349130125f61a4897c92df0d244b7496d869225b23b4c3490ed103861a480e08ddf0d24377464b8692192a29dc3490a7503ae1a480ea80b70d2402d452b869214aa241c349090504d61a4813485770d2415d41c38692070a51bc2432e51214e1a48a368b930d242e442fbaa525eda155c2ab10a50416082947905f656446ea4dfb89fa072ca3192bd27f9121e23c84869bdf19f482c4db185060a3c8154dad8692380401090809b3300449254d95895a14826c2c3490c8a40c2532c34914ca1cb492840afadb216f40574cff838e072458ec01d1639122e1a481d3091533e69a78d1899ef3874a658726999f077492a4ab9999e348247cd70d11f110462088e12956f0fc42224a5f88721082480c3bb12012786311934f201118761a48cfe890f11dc82c44598b1a0e42090c243265904766508823118a20a440f87d110421dcc0e483410a5e3fac37c987927825b2c43f92ab006e0da404292850c9a036c6ff88a9107621942d9845901520474243812111421e5430e89888f871634213426b89e21be40ad81c91052208c3e8881f118a61e40c19355097a09ac7e880db0f851fde2e187f693b7095c602478b86b63eda1a6c78b0a990d261a6834890fb023c3ca434d956e393c732834d042a381a3b3c369010a55aa1a6d4af06991d5620d8ab8869b00741a687670eaa1924a90434d93b60d32398c65d29810d3674e834d1c225c8c39889e1003a3d1ca9086331c9e3afc73985891cca1794941905f1f2622bc10987b31c6203fc43e47319d3a5c8c00e95211e8e18cc3988e2b1c82396c72e87638bca11f47c947319e8e297c74e4629a9e63e1a096c049280e1d8c3ab875f0e9e54a49b38259002a0c040ef89bd0d8218a4825812d114e4adc64396a9165d1cae39587310a69336e2cf8fce999b1244a8a4ccb854e573264bc491192d33062598526992f3a6401097a298ab036c93341ff81b207fa623c1cd2d4531162c0898493b3276477a406980d240fa3fcd5fd0ff1309e45a8c1fa582202493547f58eea1fd214fc29f053a0b54a2141a78aca58e41074179808a2a2a026c0830b020d942f2817902ee00bc9408935119639143b7882f01864934ad886130c8222fc0d380d7009a5c325dfc2bf09092ae672483910022004c55c48a78112229c1fe4b85856a2672599c2a92ab903b614080ec95c30ad4108490581e20afc3348904958b03649ff4a1b86d6286a561c58130d91276275849c8c6302f4318475d879a2522092c76302490c563ae831488db1e1423648158ebe205255ac061300505a63ae81689487074400e8f509347487c7af42758e6609d249ac58120d9240e20a90988c570c5c52143158cce0c522d2c56921fd12e637c84e30971102e149840a88db1c24b57443d960a311449a8c80875f011c91c43ad8eea1dbc6c843a59ffe0e94802846f21bd0e96236847b1ff90dbe06693350fa50d8e2b289a28383446485d40b7874a2ad4315843d0b3a0ebc1d688c115c2158c2ac85a924a606ec2b4836f1fe201ac05b81ad036a02842d28903074a07042b294d9256e12b43b481d500864be459984dd15860d8c5628528966715b426a84e789ce1582570c7891da92b3e6d68e26958b0cdc561c27b0e4e3dca1b7c8c10c56240c17f925906de097255fcb09272e2bf255ac559071e1082460c8c10c5610f41d683a509612ace14a91d89183) (ReplayFast.packedGroup 6 0xe6c1d78eb702f60e0cbdc8e1f1d6e05ec1c183eb1c3e3adc0bd8531093e0ea45de43eb82f614b45e083a9882e3b021c1c4130b1e14cc29785310a5a0fac1c184551792258c5ee8bd707e20ea4a1f44559d6e104c2c7853109524f1ca728eb308de127c5e543eb8a6614bc2968bab176206a45d7439b866e05d471b8413297638241d78eb707365ee472883d904463aea1cdc4132976382420183eb110e1e5c1cd8ea91ca2088c75d86e7079d0fae209852f0a5a142c284871908de11521d7c41329763824728821f2a863a22155ce1f08260aac74f83cd25890e66021807e85573aa4209852f0a5a3a7c9b4840329ae3aec1cc8841107e1e7c445884f07d63ab420d8eb705620aac0ba850b0e3254e4a5d8e89044a3822155c047082614bc29883af055604647598e7b01aa5e4a22ac9f91d65037e32b80df08b90e6e29985310735104e70f8ec91d82115475b8e51082e104c71b847b021705ec1c382950215104e38e84131d3e535c0a38ebb0446382222acec91d8211547598e510a0e3a7c20a87431c6e039c38b8ead30363a6473d849105163aa43fb93da8e2f15fc299884d0e2d141e22a8eb30eaa141c756474388aa3acc29785310a5a0dd423e874309825e946e245078a6616cc42a87e30f6a103c22a8eb300720e1c9b694eb10ce38da22ac7f91d3e1154756850710a23ada283c4170a0d214620d88c088ab14cc2d988510f3e11544268e5091835384bf68ebb111338241118e508ff300ec3fc4867850205d41d7484d8b6621543f1857f10cd1fe620a97968cdb19b431045c9898a17223fbc3bf0c691d7641a817b2f3d1d0e70f8ead1d3e161423e8716882714bc2968925082611dc444471788120fac42695648d27387c75b84131d3d19b694683988c6b051c70446298b66490c5614627807618862c09540862b1d5c18a82ce8bab1fe447545958df65ae224ac58b0dce1752230d2510e6629921fcce4b048614aa18ed09f082a42b212dd5c3217d075e0a38724836f09dc2ca827880bf18d423040098cda0c740db81d72fda002425584a3095a3efc00e83f9066e1a6c02f8c872962096a02fc1d7036e5fb41fc98291f7e12b419b869b02a2002433684ab0946017c24a862713f65cf4bc3907115621b1cb0f92170ad60ddc6f58de508c21124820449583ae06dcbf692b680bf075c0db97ed07f260a402f84ab095a46fa1fcc05f09564b0a0dbc05f095612b42ed866d036e0c7628897c4836f075c7df84ad094612ac336800900be06dc0d9801d04b70cdc198869b15625e1c59741b783665ee41c580910026118c900954d23d2476c7b041b39e9a04b4ab1838a825b3d34048971a80bf075c25684ab0012569c3c7805f04ae128c00e812d08b640841fc81b3036e59dc1c58f4d256e0cdc59741b783661e3c096864920421884a1a866d03a606dc09e8190836f418cb7841b38f1e04b481081d72b4e12b42558009286a017c00e813b24ea06dc0c8412da86a04b40d9813b032106ce0e9824f031a230c31496f0825b093c0da95a703ae12b425580090f1e017c33681d3003a59dc3b489bf064a569c0eb84ad09561e3ca0384a30c8a54a47df94e104ae19b40e987170576192c36189b10259017e311985325d6110ca039070801312ac25181d300be38040048aaf0956074c251805f092a15247df85110012384418e8fbf0956074c25184950a22152412d8ef91fc226d202fc495094612ac77c851103ae074c7df854904b63f8433684ad003a06d40b28e1100be06cc72b8a0d086e156c49189872a3506ce33681b303a612ac24a854909463efc28881651c22017c0a982d503ae003c1c58ef904b63f840da8e3f095a5eac95b89b512461a4c19695e31b5e3f0c4bd43b1b02e494a12dc25b076225bc0b292e4892b12ac25181d703a61d0c24a875d30960e2c1c481b502c6059c007855b07fe10fa3a1c4ab094612b40eb81d30e8604ec02f94ed2146158c53481c30872230224ad43511c619b425184ad1f7e075c0e982d5032a5f1447a81b51306125471286bc892b12ac256801d09291d0e0e9866d2b3e054a336c189032600740878113140602e4471943504b912566af8d1b1b3e367424a8b3c84b700241d9411d93fa070204fc09f095a30bc08e93bf1809047604f833106660cac18d8b6b186a2fcc5ff8545095a30ba04fc09f13b6047412d84ab185d096eadb809f04b6276a04fc09f1369096e1748c32813f04742558c2f186630c42df801d15ee073c08e832b17e60b9c04f84a51855047600e8af7023a308c0548c151866096c617801d15ee0fbe0e783ee84b7128c6158c15023a308c619825b003a2bdc6198c15094630ac3548c0505cb07343fb425baeb6095c618411d982a30cc4c4898d003a2bdc08e8c2f0eee073ca3f8893112a211c3dd88bb04b630c42de82e500e25d04af39763015e0324b0a857f05ce23b45f9882f065e445c3368c3485cb00741728af684b7188c08e8c2f182a007457b8c330eee51fc44a87bb039e01c44dd839304b50b963bb947f113620acbfb8c04823b3a4461889db023a0b5460a8c33003a2bdc0e687792a66209446882d5094630ac35485c30da104767488c311866095c172811d067230d208ecc050ef2007457b811d183a0cdc1908b6b17fe025428296dc823b30146188403284206a45b58c2d3002)) (q (ReplayFast.packedGroup 6 0x222e140850b2c152226a4b808b0385221e44b948290fb004c4c848678df6514a31cc7470c7121963b696110e4521460ac9452909b1bcc3cf457d8b3a15f2420c72b0d2d20fe03b807b02d91fe652180c717411fde34d961f20b11f2e16a875d12a11ed6b0582b30c850e669658398896f40dc25b8f6c8f3f16348174637ae7a1e7c31b90ad0b02427a3cfd3db226a460496c8fb28c6f18dc84f90a721222a841bd4637a4f64f6c3ed915112ee45ea2bec3d30931063e0c4818f038511560208964807f00fc01e95be886f567c97e43cd8ef21dcc6f9436d8c9e03641b64037806e03e443e438b85760c444c0433584a231f463d8c79190631fc62786110eea0cd21c4c4551109042e1c4810b24020f340484389879a124431b410b879a02441c485590716003c1db849121a25f1c1e6809129c2252421483890ab20e2c00783b70922480c24b8499002246f47eb857d23da491421b810b1bce1ed2085cfd70f3e01d408591fc8f6b289c71a457d8b66103c42688551abe1f8c2be838720b9042e82890d10216480a3cfd1fd082e3f5a3cbca110a8d1e1e15395b88ebb0a4454247499bfe083a0d9c1b31e9a04b41c583891c921314009855d2c410dbe0e7836e8e87129c97c4741ac3e31722e9c7410426425c85a90d90ba63fea3a0d0f9222a40342e991228ddf3e0481f841520ad1a7621092b704a11a4ebe892828cdb5a4429a46358e6625f22c2c5850d7918866d396730ddd187601d803500823b4a302c60513e23bb2302cf072b463b922c2d4bf0922006c53786ed09610a5e2ba8c6084a30a5c5cb82510c090a5e12b858484a3161414b8251177a1aa412c8ae709562ea417287408b0b0a5c3628e6b178618741288bbd0d5229fc46b88d9112e20ac2c28b970c422b9cbb7866d178118865e1861d052e09445de86a90d8a39ac53f88d91056161412a8b968c3b18d45e1861d172e0a5c362801d15ce39ac34e8bc12fea188231ac7410c3b0ba414b425184a218745cb42518d260a5c31a84a517520a5c2518bc1039e02bc1288bc28e83095c5cb42978e820a5c9df8b96852f1d0414b8bc3003a2b9c0e7877b04962da49fa8333178e4dba14bc257052e2ea45cb825915ce1d041278b6900e2066a14bc74317720a5c5e2474384b22b9c3a08b97178a1d0c2578ba88e871dfc03895748e832f142568bc08e2f1d944c5469d895a2f14319866d895619b2349c25515cd19b631a8ba9178600741258ae716d2029cbb39405117207dc4688931177a60fcbb58b888c6b0cac31a4659839e02ba31ac2e716f109460e782510f0e2da2310c24b16d118762518605a77e2f022c2c01d15ce1df4bb24571ae6e469a29ad0f7042e455a186c88f112a204c3dd94990619132e49f84ca8a6759ac3e945318dea27fc35b8ada8a5f09848b6403380665b92296d2690961142e1a58e4f13010bee87782ba84eb0f7c373827505f5142632d86590a75139e30e869a83df1614b8c40e98d221a342b88a5a817f007432f82a9064e09f400d802106665734399872d01d202fc46140e981d2197c154832704fa006c28495cd13f61ccc39696f10a6a0b24106824307d503a639b865f05520c9c13e801303de03a4c27956d067a1424ae68733035a1534bae850b07d60b243b48a7909cd142e0d6975d048a5f82284c2a9064e532a0f7c1ef0e6e109a250c65f05521a720f7c2a90e6e197c0f7858f064e09f413c984f0026008434e923d0942108a283c6b70c3112a629a820c89431ccc39687610e0e3a820efd0d7232e087c7b340bf83be091412e8623017d127e16485a7041e006c219446fa46a5dba235c0150941117691e80132a29037e11c80010ae1013606f804c88af037ca53445581be1f2a209c0df11410fae399872d05750ef61238e2a80cb019410743af85aa5d7454843a98252122a1cdd1a321520a2c8aa43838a9614a2155c2ab1b162ec42818d74855739f45698d7a833b162c4be81e281df002496540df81be0e6c20980ef1c6e067437383a91d75037e0ce8ec10b020aac0778e371c3e00ec2098621125e20bc7568865075e39ec06f8382875f3b0470f819d00761884417924d01de38dc209956d0606531c73a43a9878618d21cdc2ab082603bc8168e368707388c75942ab9d823adc0ce80ef1c6e104c155846b1d661974a608ea907363aec1589856855706741ba84270d2603bc71b84130a5a0aac759865d25f6128c6cd42ab833a387c476882f10ca104c297853108ae54fc06a8e7b16660c0c9768e7481df387c0ce803b0a5e14b4760841501de3adc23c875d2a6103be76083831d760e6c754841305563acc70f819d082a160432e83750a6214b4666849101de542c3328ead084224bc6d183bb0a92152c56b439b9c3e067401d83bd0cd90e0e20982ab1d66162c373873729c90aae70f819d08e65e543cf883511da3b020cec41305560eec74f819d1d76530c444419d88263a7c2c782ab0776387c0ce838908264b14201841b1c6e3adc760817b0736176c319838287371b9c20943838826163c297852d07061424285846f07350e0e209858f110e222c43288ad070618141cdceb30e3253920cec2ab1c3e3b047568e51081e06721c1c46f2f29069632585d8833b14cc2d9883b115221543da8749033a06943a0858313de504494242ab8556387c2098e9f1c6e) (q (ReplayFast.packedGroup 6 0xd2c191416b990a41f20b2c1c7012a24ba0b1c2e90b7e19441ab87472a6d04366508f3d2781040605d80091a720cdc631810d110a2074080832519d2058c6a481672f8a137428a85171aaa19fc0db4163a52e515412f9343197104060868885103a002419b8c63020202ec0e9816b032a5f140da816502c64c2c6a48ce9252e515412f8cb9263e0c8c103927d040a1ec403d84b082d700246a9810d10f6237c19b8c6309ba0cf46aa84d51fa10436004810d067a3552086c009066e318c69c87190cfe043426e818d02d60c94674822f1a9214540dbc1b72ff208ec25383370e325fe40048d21064a34e4631867f0202074c6a081bf19d2318c65c94cb04c259bc7d6880b301e189211dc009031a0cdc631863b03a606febb88ab5137906de0048515064a0cdc63181011a7202ec0e99059037e27c4142916d25a606dcbae97ed1e3906de96981b71e3908be4788508837f02ec82c8009064a33a419b8c63020234e40df8cb904c245b494a81b7206906fe19280bb03a604a4bae949b2fda4b4c77f416b821a002469c833718c619fc38c81010176074c6a9869b20b205ac28a8d21064a33a49d88cb92eba5fb40df8eff1f7a460c2608272837f002419b82e718c505ae0048d53021a063426e833718c634e46a486f91fa22394468816b1a821aa449b416b80120cdc6a98d3918c604043a884a5072e32e495797cf20c904360048d39066e318c33f8719020202ec0e981952f8a05946a4862b19d223c46a084a71aa61a6c17391a282030cdc0048d390176074c631833d1aaa19fc08081952f8a05946a4862b0b2a33a4086905902d60bdc6a981bf11ce237c40f88132c6e4a5c2238289074905ae2668c62821b0b5471282f7021a32e2080d5430201043622c8d48820300246318d39067a355433f80bb20b2040407d818d09ba0b5400e81d3084614540b582f7137a354c050843b22da0a2408681f7064a33a437d8263037e239446f87e5258209045938a39147a302c475861b0c2e089c114823b00da16e41179306821b354c631867f05aa0434351886509ab1bec26a443b864a108c28a816b057e097c19e800905ee354c26e8d3918c6355433f82d519d21bec0df88e5100e234414c82d502a245d4367416b801234e4631833d1aaa19fc0e98cb906020c94674826122da09dc72d82791b4e00842b5816b07fa10ec50444238012318c16a8d49084632e4180832508b233a2284c4a71a81108e004833d1aaa352437c84dd1a720bdc6a981bf11be204c211825f252e13561928ce88847002419e8d551a72352437c84dd05ee354c0df88e7103e074c0c689bd064a33a447896371a82111c25284232c19133665c96730a5d116625388171a81066643c87bd091a068c0cc80ca81a303446c841899dc20622211d7cf28e9062676e8a231ee10456a0393231719044e0508248821f4d9c284935881770cc40e981150226043c19280bb029206240da80b90a8616945334189941a02ec127811503a6063c0948f828177052400e81130176074c0c487692de102ee25784a5022a043c5068189064a064c05d926f028e108c00a89dd25f213342b5855d0cc2284c29d919e884706240c980bb141a005426a95a50be61c3430c97528177064c05d842729ae064c05d84230eb6062408781d3002a1d4c2b640bb8226283419e8193022a00240ba8a110c66174422c88f50d36321c4188967229a3f9c90d80bb0d2528460a3875a941b007412e810f022602e409b818e93fb515c94746bb8d760b42359cd17277e362a0e8c1d1039e2caa316c71d26990496092862c8ad3167c359449f8e9e127a1e6c7752259081e2b4820686e317441b840418efa0f32019c04100651b4e2c786d2805b06ec016480383d2200a04ec40f0139278e3af8be2873f0d9c1cf438d86ea0e324d1c351134518b63168e2a8e5339b439445e9802a32ea2d5c7810b550c8e09483228357278c429402d835600b21d3c5e9074d0b2e13682ca86970d2c164838a93eb3fec110905492ef0fc48d945718ae2146c4bb49efa06627bc110821b1fdd27be80082132025279e81990ab052a469a4edd05922da0a1447f49b1a96652c4ba482212bd647124c6d19922f257ac852442b8856129c1d94989848227ea4c3c1ed0aca083c2b5865f150525fe77c96f092f706ac0dd8e0692ef2af4874445f89460074bac951508be13145168013137e12ac3b44965a732506a4b1c4f917ed255601c922892a319ac159494983ee3f823cfccd10f3e5bc249fc5870b06483a497c5ff17012496149829120051aee98f86bb2ae523061ac93c507991cae1ac93c51e911ace359872b1d4d1cb66fe8e2d1c4d179e0e481cd15c512a6396873314ae294c25442cd8c5e179c47d959c840f15642b18207059916be3ab8a63059e0a9c2d74711acee25fa30cc5c71ae510cead892470b650dc63c4801d03aa129c2e589e714de00541b885c529da1bcc373814724ea52bc30c89e12ee210cc2e99033214a466446d91908c3317142e586db0a761c4430c84a7095a1b9c4fa89e5256e36544b386bd2f0a47820cec645033922b600e81d5008601fc72f81189143310c16e8c568f971d747d2461d8c3a010401c8fc08c3b443c85a402f8c3a5374784802f1f2102ee05d8fc5007242e205dc04112a902de05d8439016e0eda1cdc7cb0735) (ReplayFast.packedGroup 6 0x99c95588028aa30cac08c8bd10672377c2518dd709fa0b946ee813505c255ec69d413586560b946ee83391bbe1db408c8bd11a76141409a96dd0aa104d619c8ddf0a0a04645e88d3b05ca3774174876d003a2d340e38095026a15461908cfc826b328441188c51042204c41487d10df60a3409a93f3267a528c955899d17be4a0a282c11917a234ec65088290f7a00745a684fd0a0a13c46eb819b1ba212ac0d48d77116e36da2a1c24b013d0b96172832b1a750b9625693bf1bad046600e8b4d066234ec0e6833d1bbe1dcc0048dd7023213749b8889b105658c4172411982320cc469d42e5866e325208cc33d0012375c05d81192f8a374208ccddf003a2d340e7948309c6223c448889b102623144158337064a325467e88e1289261da05cc01d169a12ac2568d771bba128c6e486a905c9023605d92fc808f1cec3a28640804f0abc1f5833e80070074ac389a70032280405c824b047200542d684610c125e0c24582ef05ee176c7f985430d3a4adc046833f144e011c25581190006009c145827587a609d22a1c08b118514be558905883d707940f5909686bb1bc41ae452d9bfe39a2295c97d2a750dbe38c87f6859b4dbc44a87bb039e4b841128e04833b191c0ce400b8ffa155c327800b0fb1096e16a860513e2096c1498ff7077e3fd2135c9790f020054397864b03c616343c088fb084209ac12182cd24ea5bc2135ca5b2212100400880190042449a0cdc36f1a3609ac6af801d167a01c40e6852b1b361dfc0cd824f1b3a17044cb8d93269e0e4c9fd419b84d6357c038819b013d14ae1b78d1b003a2cf41358d5f095a367c25182e50d52365a28bc94913bd0c5618a876086df09ac6af825504ae092c59e8d9d013e01c42e080a70c260dbc6cd833104a2071c42f84ad1b3d09ae1358d1b0956145c6d08d9b0ee2095c125809f003a2cf46cd81cf1b3a4fd4198946304a1145e13583331a3509ae255826a884702ecbe2426b9b3612bc6cf801d167a073413595331052225cb0743dda646493c3c4827108d61d82032c241137a0192152c2a52a710f5e1eb8f371e750f5e1df83c322c10ec6334842280eb0f7c961807507ae394c16fc4a70bb501d603a801d07ba4adc47a83df1cfe49d41fe934f04ba0cc4199852882d73ebcc07916a80eb01d40b542759902320c5828c7b2f1e519c63c934f17dd05ae1ee801d07be09d40a88147029a25e42ed81d524ea1da403f8e1d0e86129c36d805d05be033c0b58c7a80eb0f74009804300f625e42ed85170d8a1b9c3a1886900ea0ce419b8529040e1af44ea4075808614ac03d85170bb61b9c43484a712f2004c3a186ed0022003c1ee801d00d616b46408c83160a31ec3bd81cf2aea579c0b5807518f2182c2cf8ab507623752295c2d500f6145e2ed80430a2e1bcc81945178bb60f7446386e7131913563a786b70a5913360ad8095293e507c3e4873b10f612fa234c2e91bb109ae1748d9e837312ac0dc82d5003a11a42668b31169e09ac5a084a32eb62d1a135c009003a2bac0e481a916924f1c5a8826b2789133616a81b9003a18cc26684d504b9133616a81b908d201ac31991bf05d25dcc6dc4469803a2c8423480a70152027c26a8d2888d3007459080091736071c6858d3d00d611a469484cd09ab4d3c251855e899b027c309885e88d334f4685861110bd117e308877b28b502767a681472e9211a4a598f4d077600740a39749029a1164b0b8aa503aa232411091c51fb6384c4d895b308e648148ff865d08be602c04e91ee88d31164b0b828f296511660a88f4c887723d48e892b688471244bcc94be874b576c4f04397aa2a4ba21bcc32329550ae64448420850f1b9c34b8494831f12942324141a202088410f8ede826b1bec1bc4119849a0502023d0d71f2e421486990d92b624904a8f4027831e167c55a9097026a44c47d79027301e020c96c95b1007205143f9924d1e721ecc41b88a9013240e473080710c661c643138461067e3c042c68047004e04620c7c2bf1b4e0fe49274135a0ae45ac15f96730269000e0a08587052a0e1c01e80030fb61f7c3fe88b3031e0e5c143916b134a392c15c9200872f3ebc4d28e4b1fae0ae63628686850f0a1c12e924f0c660afc898980f1ea50a1e11c92d92262076615f8da707f1063e4ce81d9056a0c0c701924f067e1b741218a2680070e1c3f087c50fb61ff492682950006063c8a28fd90bca3f24ad883030472242c9278b8522cd063e1c387dd11561f7c459829508f61c748e9855108d2154c3628fd31c963eba001cfdd240e11ec0bd800282830a1c32281410a7614ac162830082830a1c32386450eae063c0a09148831f5efc4be86e907d61a620a0c6450b3e2ad43048fdf127e483c15c818f028222a492695b104724b2c99642b9810600e40f29059049e493c99695db057e012c8f3916d107a0d9c562428788c23f7c8a4920f04ba0ae411c8243050e1d3496c888b2c16006c53842b988c2483c7ef825d07f208e4143883d25b10a1e2308fdf127e08e490795b1249a22a43f9883725b20a040a28f69042a448c304859f156a090c0a0852b1c8e3fcc1dd8627239105060c7835b002a1d5c3a682870282220a143c7190572181c2c6978684e7435c9ed91c684773e943e595c8845f23fc14389da840f2f1c3968ace837f45fc83d41b7a956)))) (q (q (ReplayFast.packedGroup 6 0x336c11c83bb002e231c08295c0825f0eec00b8339118e57044bc932d04720c9c0748105abde087c8b140e9ad5257049788291052a55cc819401786720eec074859f002e191412b8783049e312caed818326461634a03924f265a04bc00d8019074a0c9c19e85ad1302075c3218235059e1a8c989810507fa4adc34e8a4f18b233fcb444235858a0aec0a787091bfd075e978814914f5060e074824f249e00542834017802a005c9db861f0401041628c810482574cb41d2801913c903a600a86450e2e09641dd81832de2075432282350f0603a44c8870908da0bea074c18302561634b7881470776191400a80e9046a501c0eb826504f723d435e819a84cb0ce43228a27030604ac2c696f1028e0eec12c801501d208d4a0381d724ea0994236825707fe4adc5279035033509960c1812b0b1a5bc40a383bb0c8a096400a80e9046a501c0eb81d50b5a0994130822e84cb1a8c12c864304ca5cf4582969f19010996b788259077607542e98261864e09f20ebc2592de2075493a878308064f1c47d842108ce1004baa804309624abc240827f04f6174c487412b8776060c3c181a503ae1c2c9e387090eae19143c1833d0255075e1dd8783034a1cbc3ab8645046a060c12c801501d20984b7888f503ae0754934928f0e0a09fc70e843d0f6909861dd94de846b1e0c2c58a61040300543b284828257501c00a84b1025608042c683cf2c1221f435c420184b25bc4210927503aa27940b989932f5e27ec2ce92448307060ca70823502a208040c18645002a36cc3c1814904c211b41dd9407094638cc13292b704cf395c83888c284cb43940cd4261846a08040c183390c8a096400a8db3144e05241ad84dd02a20b5470182c12c162a5c84991ba846b08040c1878324d2052447a8645077608d42c2819a846b0544b5495c111ea45bcaf589d884030eec32280151b661e0c2c58a60830719140c180151b661e0c1dd858d034a1c243ab83cf278e5824009899128290656948927a83070eec9e384270306191400a8db30962125c51341838c8a00546d983bb0962095c19383390d7d005e00b93b6820b2b7c51340e98aca15ac2ae83072a510236046833d01d10236046833701d1023608c8d391696080467d8ddb127a208c4628821102620a43de80e9039a02e464981d301760234669886728aa05546e7819509ba1454b60819a811b4d0c09482f704be0234a43806b293103a61008cfb023234e405c8bcf278620844098105192603a41328dda81d302e400a8b4b023234e41008cfb179e4f0c4128807101a20a43de88211026209c45d81051926060c04a819b046a334c49c8bcf169602e408c820119f604140c1809503361e0400a8d3927862094403880d10521ef44108813104e22ec649823519a6023c4308159153e2a8c18592970dee1d1437f87011b9e1d8447d870701d236d46128c9d008e15dc3d1423582b21df40e682d710ce0984a2a8ddb1b9e1e0428988fb04ce19ac6da93cd0531060e6498d392786208440988290fa2209440681591696073400a97ff030636d426e82651bb608d41338cd2846b4f0c4108813192620a43e88159039a05f407b87bd153e2a8c9a1825f06166014380823484cf1e0416b88512cde1bdc6e387390d6a1c1c1f5426582b25224433825f04cd04165e7820119f6046469c80b916964f0c41088130672376ca44825f10521f4437d8823118a073408284dd267a4bd417e80f512a1041608c8d391696080467d8bcf01724f0c41088130672376c9f988290fa2173c0cd94890df60a0441188c510c21ef40ac877d039a2a7c55182fd020a0b94132866b10fe1c843918dcf0bf617d41fa83f1082605f406c82358efa47d465780c90146029411a923b2871104e0bd88fd117a4b647fc43f581721df41a08b4b153e2a8c1fa42e5856227fca6b8426820b041405c8b4b023234e41008cfb06720bf45e793c31042204c6ed93f3291220a43e885cf0df6208c46288610efa07341a08a9f15460054132866b10fe1c842fd85f505ca0fd66da86112ffe02a49da84130106194c3d142e58d1e1a54344856684cb4f0c42d8820820b046469c8b4b040233ec5e780b927860ce46ed88290fa2073407a933d020a13c45e78b4b023234e405c820119f64f0c41487d102b2073407a817d0126208440983391bb64fcc04185cf03360fd4a44825f10c22a7c5518015268632ec669804b04ca1e74427808725de36d41f8914e84cf4d0c6694201895e35d405c81191a721df45a581cd125617044cb8071013e36d47f081f713be0b8c16e8c933012334a09ad6ad0a85046605c81190666092c198809f17aa2bac3b784ad179e073cb5684af1759046605c81190666092c5a884ad013e071c6ed8ecd27ea3a0208cc0b90ede0c6c125809f095a046467d8b19039e623a08cc24b013e02e419584ad0232071c3b796ad026a15142578d74826b071c05c876f311e324a08ccb4b0a8a2c1a05cc119066602e208cc0b902322f4400e8b4d154e2aac6ef81351bae1ab418d8cfc826b08041dd84ad026a3a3434d85db237e483205ccd3b026a325417180b92b6e375a100c4ab1aed04d609a85511b920b946ee82e10672377c195811917a234ec6508825101a00745a6882128fa0804a258823118a204c41487d10a0a1db4555832119fa1bec2e793f31276) (ReplayFast.packedGroup 6 0x3ce203fd6f1256650a4911818d042a43c437194e10c6601fa0c6c1252de24acca1481832446421486c8f9720e61794041857f031a0f3c08690c30c8a191c1b3859703fe425c150850a838b052c00996f12852060c140960b102a05a429d810c824b049477a4193854227cc11b418dade21bcca1440c18182561a0a5c00726d650a2092cffb042a4032086c01d2b0d039e86c8f69043e466203fc4031ea500be022802d80ba0f6c03f4007a27a471c0178f4f000e00b485a8fc1298e49343ed936d028a45e41108291238a060c8e4402f9f8242d4003802d298e49343ed8223042a4db48e29115043e0a040c1859f22f23c0407282bf02d2082c1ad83f8800f40fc01791c5000e3d3c11190b4805f00b485a8183239200bc1c34007a07e039c85a802d06b6052c7e094c7249a1f6c1c3936d2392001c14082890306456cb908311061e392c372812481cf42d481f803d005a160c8bc828f24f600be3ed924d298e3f02016cfc1216a00b48e48183238a00bc1109178805f00b41818007a392060c8e28083216a0d6c00382392b621fcc3d982231e9e5c840a28a3700ba090481f8a01069200bc0c68026800f47241578083216a00e42f2858303ca052481f80e71216576c8ad91ad051203641b3927b0fb649343ca804b000e12a4bfc40e783065c82017d0b50072470c47a9276805b0c0c016903f005e456c07382a328a20afc0a2916e81cf00bc8ad802d207e42d4181917905224b6411c80e5054e09f4a2885650cc64a3c8bc90b51896087c7a7402f805a40fc04190b5007217942c181e50516193c93d92d90fb61f8c11c87fd029245e4017912123821f5c50d897304d216440258ae1222900be85a828b005a40fc01c858324f61f74455951f2386064c08680e70fc21ecc96c8239060a097c1819179005e06040e281c711ba4adc892980b1d32159493e896d028e5bb2017c0390b060a2c93d87dd1156547c3f087b325b2193c2f287c90f9e1f4496088bb11ce00bc38c82030c06100ca6892b68407184cb60923f2a06086c475402f8b0649ec3ef88b3049a1a0c363802e821b42d401c858324f61f74455951f23861f843d992d901061794a6294c90d3a100c26085270e320ccc16f824c805b42d42c185e50072020c14a92d9059e0b940ba8239070e1f74455951f23861f8c3f087db06060adc086802d22b60364101981306ce0da433b91ad236e4e742018c96805b19a496994db05420ce4b5889a1144a00b426284c30592152c2a483bc821b42d41c387df11660a5401c8583021a4e7434192b70c9e606c8ad410d82ea42d41c387df10221f8c3f087db052a03d433583030e320cfc146825f05662894101836905d646dc08684c1095a2b1a101d0b5052a1ff406c8557056a193c0f287a10fae080c025859104224452175c2fd14990a36181915b051a536c15082b505d645e2172c2e521690ade85a83870fb61ff41ad836106be0ccc1959179056e0b9646d91c0856f42d414a92d322b603642ab82b5056e44542688e40859f42d42f28083052a4b6401c8583298a0b3c12682df06620ccc1958b8285bf18cc47742cfa16a0c0c14a83870fba22aca8f91c300721f843e2926d23821ecca648403256e130438c82cf25a654f48ad42cf866e149a143c083287256c213fd2ef28b24dba13cc415287901e603c89ac84eb37348c3426ba41a47fc23a9054828305047dc4265ae1e3e8a130c31d1f1d067623082af0dd2162cad5858b04ae1ba418081291502171c00a942d033909362c18b10846b12dc81941ed839a072457740218c2200820ebc0a90c224ae4646403f807e3fd20c1c6e70b16060c24a9645050e166c1f541838dce191432384e7067238c2082ca03022205ca033cd891a2a4d045da402f8c2600863ba864080230e149244003805e000c927932d06660c9c19e801d04ba1e0c322823480070ce40178523066616342ae855b03da0cf403384410b9a0c0416281050486289c25581830022008400141838b3e07b42208243156a0c041028149003a16b40c183fd11ea582c13a869c830701d40249253139a230a082c243005e0ccc19c81ed0aba156c033844106020b1451387c280cf00bc12788c6805f0ccc08285cd136a08e4193855d0672060cab9810500ce167c19e81d72596083c15a927d25f60eec2c683df005e18da0ebc3270aba0ce40c195730475060e03390330b1a5cf44c6410580ce0ce42c6833d020a093c996973d25963a4a097c01b259641f2082c3390bb61e040338333064e16342ae859f067a4b0c0828e0d2eda1c2409782790e92050c50f822f235504be70598210b5e287c213819a820b0ce42ed8105049a137496183390bb6041403383330b1a156c074973d04d62a32033c33306720c9c19e812f0b9a007412e82430956019c1e9934e80cf07b42ae855b088217342c68183093e09f496995732b9a289c0108e1d00ce109c92f8643094a0cd20c1c01d15224e0411d93130c8613741748c651602318c1668c5a825f03a41998339064e15742cf90172bca04bca4d823b114104be25695731c3a3f2a082c55d0f024cb4927984d00360982074c3bb002e18542cf80170776176c3c080e9003a49d403a8c4b271e23ec21084a7303a3a82074c3bb002e03a416f8ef881d304bc00d83bb002e0ce42ed86db118e25e419380e904fa)) (q (ReplayFast.packedGroup 6 0xccc6c742559b0609540048bb284ab363412a8b37059e0b941958c7285cb071c37c876d0a3a02e216fc255166e025443a8d6680f301e4167c15902fb0c6c678407984aa2cdc05c81c7065631cc07f817d0f9a1f4446888e72f1a12b46c78d8d05ce01e2165c1590df6140c3b8851d26e24b7c449888f112221dc40992bb29124cf412f8475268624cc1958c42856f1bec4d642b580060ba46c6412b8596147a08ac11505aa000c095417f8c1e4a7a095c5db19a104560358115066e0074001812b1a2a2c6c6898d09051a2b62095c01d00060ad4b3e81cd06b220a43de92e11539045665982d5017a18bc08a84a302fd045605e801d000640f409581151d0a345458d8d131a165d8c33b83391a2d04564fd8167022904ae81e8cb305aa04ac00e83e7056e49d410285e90006419424893bf0bb63a1468a8b1b1a26342c51d9762856f18bc05e8cb305aa05fe2af84428257000c2ed8d70822b0ba415b40198d52073c04a84fb223a032c11280a10342068c876844502fe12341f180db08ea102c20c400385ca32cc80b801505aa04542c5858d000e000c98f82cf054e0b7c54c400399660b5480b824f002a0454a0380030ab216342c583a5265a2ad41648019056604ac1fe92b7153104ae5568a02800716342c58337251e4e0429d932d000600641d28c7502560a9c1fe90cd256e2a3a172ccb30252405c12c82d508b60ce4947938119a249d425a805d07ce19242f48007059e1e3c19b82a9151e0b7ebc38eaf09ae1bba167d017000e0a0420193db0c6609cc84285e50c3a24d215bc0671af10ad61748b38854702ec21b428d838e07345ca4269a88a0002046c01d011909366d38738848f074c3a88e00846f0dd4000421188fa11c4828407f85023c744f8903500fe084411b824703ea403a123c35b057e392c6d396730de21b7c0a7813d048e257a11bd02920450846145821080ff3c744f89035049e08dc807807f2c1508de16a81f4842341641448f1c84071d3c2498a6e83eb07d400341ff991e11f48da41f583ea085470c8151080d07d600390d908fa3fea0f5c2131e5506967cb90d7082e434a0c9d1df08e2479a0c6c375106216042bd8183241505deaed8e7082d736bc8ca414b8aca167caa54107806a0df2081c62711963b5a079d6cf0c79039eb438d5a81af309c1e640d389ea02e2062d0e31f36105485c40c38b92119a04cc0d31d05025e0798804810f060c7ef40518bc6164c1b385770fb201441b3883b0f2a114c366979080c316342ec40458f0e08ea000c00700020524a6b814719a100b68c8822123fd004e06c82868003001c0008045005a001c00094af1ce500364fa9032801708846b640018016001c0008cd12de200341278614801b0f646684001801608e40008007001a0184043835b0b1a1b8c1ec86f3109a191c92481a5280e284c0098168810f01847fd92230de60a8484b80d903d63e5c86b8f0f04720f3c861836700a20a1c84240619e1e488c11c942921aa090c043908503d2435c7fd8f9700c256c404187f310d61ecc04c90d106d6036c3d0804b00da014404b90c302ea03fc4eb92c7212e582c2548cc12a7d026614089a52c1611744fc86d30d6a0faa043d429210a07a486a8f0f21ae3fec91182391f2e56c404187f30f8a018404390d10186026406c8905212d02663d987c501321e82061d42906ce0da486190cb258e1d5484b89d72a7902667cb806d020629744eb87552195021e787836b01b61e84028810b218501867cb95b1249a22a43f987b3010607a42bb8e4d08064a0c04c94c90b62031403680c302ee05ec4eb841b21960da445e8e3b0f421bf406b80db071212f2006c00b000e00340439429048608e403040879dea088c82a4061838a0304a14808700c23da42c7916305020a240738f3880c30304a148223241a163c0308281051245a4073c2bf0942369c36c40c1a7a2482a043c29500c34b64913400d801608e40038183109a04949598907001a08547b4829522c50036891829525b23e9a005c007001a002a017d147042e43c2006d4af005e39ca005c0070016003477a8ffb043e088c819884d20a9003691180611e1e42140a595db218601441b381e903ee01fc86b8f97212e020c06c8799001a1e74143879b0f5e021c42690d4810f22c442a85e506ce07a440085770b264e4408387d70ff6103c04394eb0cae207cb65860680c30184073807f0181039e668818301cd030603095db244605ac0c180c10512604479c40c18306071491395db03261f843ee87b31156030406c818c83274db40fa920a831b020c0c1818d1eca3d9c0fa81930fb507168a382231e5d064e04182af030607940c68f651eb60d9c2c995010f42195c0258f61095227e20c6c1e50446539c8f1416b83ca488c9078f692292479c7ef916d2c16020c1b3805129ea4db2030d223052a06340c983870fb61f843ee87fd0f6622ac060899d056a0824105800f00c215642b2801d2b0e236c319924907221294201814f145a450c7a99200818345ac0b591311f5e40e4a8186330181064e6688cdb249e1adc3cf418d80fe052e668858d265a003c92d407f86b60a8415f8e4b249e5c74bcd895e8017001c91194292de2060c95989e90296004c0e2807f1e4a3cbc7878f691dc63b6c8b185e5010624fc93d81f903fa1f6c005924d0326) (q (ReplayFast.packedGroup 6 0x573c3518c7319e22b2c66240c1801203041988d872b6e344a060c331056a344a03ec079176501a603e972a80a31bbc23e9786809b01443d64043810610542c0804d075500d60e680f2805f10540cd402d803a00b4021813f0ed20c3c93a80430912017409f8133028a075415389fd1c4100b600e81d5000e100c00180350cbe5c8c0168069033a12145df970505820bcc4a6837f04ba0c0c4178239249a00bc86b8233210900be4b08233005d01a60168007006a5c8c32f801d03aa100c0c1970506fe20bc9268069214a384c140827d010e0c0c8cb94c7226d01a600e8035005a100c00381d500d2021c59990d72b1e4212034ce1304420a3c0c19054805b00d4034818302a200340038f1f030611cc01640698182109a01ac01d03aa001c0358003006a121c0a8814d1c3200e4334874308ca176c2518491013a01a490480c1b0361082034c0030bb611f482a90530d8e49c40618d8d244a2ce201cc211307100d6003840302a220c401a8e931c3a1084213838d1c2620d486a90d91166511c326981b21a100d600e815103aa000c2ed89790e865c8c70e801b86fe384c41c90d91ff643443e3959480070304319801b0006060c01c90d7034a434c78790d924765e84457883703de000200dc0390006006c7fd800106ea3abc0608183010e3c3c01a90d70c6642142aa90750c8a191cae081bd1de1006e0018069244205a400080c1030618cc00d82e482d30304201817721ae006c0b4417788060304043841502d3538400340c1818200e486a4125a1b23fec3409096820f434c90484d720a5030601c800100063c3c04380690c660f0c2aa908480d3435c01cc0010037021c01c8003049e18cc1ba801b19a250a406095db082a1164034401b824a041c00d8633010e05a426b905682d300e420a893509ae179480d4125820e006c1ba8003049e021c0b484152bd62764aed812482d345dcaed92b2820f060c1ba8003049e021c7b482912d52576c10a912280370dd4001824f010e006c083818305225aa4aed89b6820f000c083401b8006006c083c14919a101a649a85e50389006e1ba801b0ba2041a00dc1490006093c04396f1265a006c0348169082a077a0b4c66b2de24f6c14087cb0c8a191c1a54069849e0dd400196f12bb619ac1dd95ef2a525aac10f81e28007051c16f825902ee000c1dd83712a520754a57861d000e060c319816905d63fec82c90571c26417c23880690bc64144c05904e85d718cc17590d705cb436423e82e485d718ccaf582eb241d05a60bb825900060eec0ea818305023874b058169102a14ea175d5eb1c2656cc82f84732412178c901980b23e50b7e12c817700060eec1b8940724ea52bc30e80070306021c20197dd082a4ad41bb88f52f0e0ff4ad783ff0c465d5490084b300861bbc14a8c54800705440bb8371000605dca5781832e7a051c749400387be095c001417782a2000416f824f06ea05dc04e42e5a0ea421216fc08705be0b941ba97dd2fc60884b9e42e585be603400342df8c66021c16f803b00010b7e000970706f620cc45582df2506482c86b8221232d0b7e8429147044244da148c633241e3da42aa914884e356c484241e38c3a001c31992a31ece3c3c7b4905f1c2657ac2f1847108ee3bd47ae8f611c363d8a083c24f06e2041c92786f32de1041e17b86b70b960dc40c196f105224cb400d8d8506e25bc40c185cb05220b1caed83a50f12171430e8007002a18cc13883dd08d6078c24d85df256e16bc0ef810712690a46b788725249e1e24c264107800e5aa44ec87632281021e0838fdf05ca3e5c1488edb010e3f6cba9840d044228dc7db86d905e23892043c107010d0a460838fdf00d60bea083cf97020e0a447db866b02922e42083c2df1db619ac17280011f2e16241ba82eb04463f6c18587e10fbe20dc459810713520eec1df801708064ad447a8fcd192e15f42ce8305248a1b140c894071cae0e0c0e1430b8002385c7cb42eb85be3b6c7cb800108fa3e040a482ea85bf0b9412c80011f2e16241ba861d02a23edc18e829106e20f7c0a381d52a523e0416f94b71f2e00041ba847d29c6036c7eb980b256e10840cd42e59f2e0cd476d821f05ca00741854335828e0cd47ef8f9700023e045c8847d06d20eec9ad436980020cd47ef8f8108fa0074172825d02a20c7408c85da866b007417d82e51f2e097419a8fdb033a31d44e843359f2e08843c5430bab0e3eda17dc18305f50c1e00e81d485d7087c7db42e585ca3e5c00082eb03061bcc7ef8fb7043e3b6c03a8147080657ac7c042eb85d63e5a172c3071f2e0c2c2ed8fdb05ca0c1c18585db05f50c2e7cb83d307aa489a183cf9706160eec19a818307be3b6c10f8fb702920c1a19ac00106ea0f840a8831d9fb63e5c1108fb686173e5c2ed8fdb0616088c76d430b80020dd42ed809d049605447db8115202d0c1e7ef8f970002135c7c043059fbe00041ba8fd70e96562a17dd2271f2d0bae7ed922705cb08840a88fb685bf3e5c7ec847b08223f72167c6432ba202bc864872b18c5034e6c382cf17660cf46c780d326550b3e6c3932b09ee02e212ac2550f4a361a12ad67d003a2cdc04a8ca7015235bc0ee8d8d03920d4417489b52a6602f441487d104aa05549a789bd220d095600e8b3701721404a4f407984aa0b7c03c425584aa) (ReplayFast.packedGroup 6 0x32943dd8017104e21b42d543eb98c60f0464483eb1d4a24ac2e0877d006a51b421996dc87d71e0400b92ea85e30f040388881110a1eec415882d27862fd41278ca483c70ce4193808f18a251ac1f184af0666318c1e082010f02078c644975f05db000c65241e38c0212d2047c4af06720ccc100833d007e0c9c06f87810e320bb4047976d09ba4cac1f88c4d0a825a64447809510f62a4c47d84a72d25023e01f86f70e12078c272815b265626cc1f889af189a01c42a095d7061a223c4488895012a023c049881310f64aec3dd8e87097e060406692e101b217bc1f680a5286d0bb64cd82ed05bd078e0f182ed18c1080619e80df0f022a545bb8c7109ba139439c870918dd037e19982010d1a1a4436b80df07d5095e26b81b284031a34348846b04020bc208cc2570231130e6718d3709864a5c49c8cb689872144a2a8bcc891704a44fe41ad835a122a249c759092501f60e6807c896b000c4da42038ebe080a096c3bb025910ae257842a89271d5c26543d3850233da13dc55d130d07d61be8d75125a342a05ac3370006130c1808129041a129410683d3136a4d3c26187d52fb60f640ce82d50012074c05d80b511860644516849304f502d605a82450482242494392b7000e2b340fa84b4898712bc10643c388a602ba167d829000e0f0c95140ad867a02b2106c003118d02b61dd8003015a08dc37984a7013a291c4af40ad8776000c46380ac82c349644da40ad87760cdc180800305aa0024167810100820d544128829104e23443de88bb0986170c05683c106160f9c10640ad820204a400481d3017601c445b948b039a277c05081f7137a14dc0b089b51fc24fdc6448b330159130e0208355104e22ec6f6837f0b8224ac71c8071039a30ec28b8dbc859f0cdc180800305aa246416781d1098603446f98d5b056a24ac00f8071291630fc30589df014207dc12444c383a2074cadb8e851aae0864b568071132e303c6998fe1017a07dc4de822d02ce1fa44438d4c859f0cdc00182d50b865d3c1678d590cb207aa167d74f12320024261947f039e224cb5982ce898700241f884c32c4912260038c8f22a611c4503446f88de555a01fc0c7148600fc244438b86c20e2a277c3610695139e2328f1c89af112412a434b84860d2a268cfed01390efe9bd976e8327064c1df909c899b0f549a744c58cb61a7a06fc0df1369130e26e842308b905de0bb86ba896f00e4003401b8306054400d44b5a24611f4806401ba95e001cb918e1d000601d420183df060e25e42ed88310e8600e400d44a180063d8c03a9204893f176c906449b928e41fa24ad2b72a1623d2249c42111122ab2082ca03028604dc05d8421084e2224264810488cf395c2338a0288ab130470d856b1cae41c450143e785ce16fc3fa87471bf10996308905a832b0ccc6358b7718de315c1f384ef0999030612189b4807f0734132403388aa00cc01f403d80060cc44da402b807a065200ac0150055007600e80c083db00740f64063803a018a08cc01d0231074600e81d0892300742f3448b803a1c42244c01d0ff1121600a883e875300541d44483802a122a23bc01d1b59119e00a88a682db00540b642bd802a0af2230c01d157d117600e8e0e88b300748b24453803a3ec2221c01d1c41110600a91ca887b00745974437803a43ea20cc0152181104e00a8aa88823007493a40c7803a031a0b7c01502dd103e00e96a0881b0074758440b803a2442203c01d123d100600e891a87ff007458343f9803a2bfa1fac01d16250fc600e8b0087cf007458143dd803a2bf21ebc01d16110f0600e8b0c874b007458b4391803a2bca1c6c01d15f50e2600e8af4870f00745a24385803a2d0a1c1c01d163d0dfe00e8b5686fb00745984371803a2c6a1b4c01d16750cd600e8b34865f00745a0432d803a2baa18fc01d169d0c7600e8b20863300745a3430b803a2d52182c01d16510bee00e8b3e85d7007458742e5803a2be216fc01d15c50b2e00e8b14856b00745af4291803a2b92146c01d15dd09f600e8af084cb0074576425d803a2d6a12cc01d16b9095600e8b22846700745934219803a2caa108c01d15d1083600e8b5883df00745a941eb803a2cb20f1c01d161506ce00e8b24825b06cc332812c832b065473041d583aa086410f8fee83ab3e3477241c5a15e088c8d340eba13e0a548c140c3943e40d407580c2837b06945dd8471233e060c8088f3e834b467c0c181a51e9607ac78c41a5ae2209920bec2a1158105de96585a5041905a61eb915d22b20f0479a413f812a2eb2099c5150845034e05081a32a4d030665f8353039a2ce203ec1cf051a0024688407980f212b403e8d87003a2cdc0e780790172129c0608d7d17660ccc6c782cb02f9030605c801d067a363c27a832519e21bec59b81cf065a513c639407d81a6344a03cc0b901822ecc03c8d1300fa4d046c3407d80f2007403e8c730266045412e413381822ecc03c8d1304aa359c6c680b9094635f43549655278e363a03ec0791a26007459b8d8d017203742518d7c80f303045d98079017236340608bb31b0e01f4639832f1b1e19dc4cc831919e101f66c682e701822ecc6c680b90266363c03e8d871cb2224495d832f063e31cc2128cf080fb030403e413381822ecc03c8d8d017219dc0608bb31b0e072c77996231332))))) (q (q (q (ReplayFast.packedGroup 6 0x128c10192fb0aca15742ec8f4d1df2467a101c4a3095a1194088820314b206f44718cb2837b12b408891bd028e128c0048e0b04a2066c0de84632a2a4bec2b2855d0bb211b4b758d6b1ad2140cbef41bda37a382c0cd82b11009046e04784ad049a13740478009037a33841188d0704a2046c68e8d250b861aa40cd82470a1e347c950823f061203d465a82ef199e157c00197ed00ea0272126c08f095a5ecc123c19b023634741188d071a4a1aa42e181bd19c2023c00482511a4e38bc3b69603056d06f61908b1d0462341c038808f0012094400c8247095a066c69280ff0b8619f436788d711b221c43f5822d03ee0c9c6938e6706de111c0488147029206f2123c08f095a293a11fc019011e0024128811b1a3a12b40cd8d25149e19f407f84eb089211fa118c4ab011d046e251808e81a719c4944408f8006034c2578d251a462c74690819b0b7e5d8c0478e2e81a72c7468380710462000c0748c031a4634846838b1d0236005c6938771039e17044cb80bb015a34649a780d3017a3d9498582468463000c6918d07163a046c00b8ab900e2170429484a08237348458e8d071a4a01c41f7811b014e093c601411b963a3484683960f112a1eec0e780cd014e300c3bb95751a32348cbbb983c81d308e425a40d3896a348469180d31a0e01ac58e81cf0499034e6908d230ef601ac58e83d52aea33e425a408f963a583c44a88bb0e3228745108d230b7e1fd489997630c1a183c33d866f25110066074801907e2000c632808f16ea31740698c6309ee09fc1f1963b000103a60478b7507e2080462c40d38956000c6328c5700320fc40478b75038e034c62b8c5d011e2dd400c800318ca0fc400b86430b7a03a4bc78c6281d34f1c08d40d398d21dbc4cb401998b6006425684b50d8a000c11f934e8033316c131801918ae034c001823118be4d3c25180e88463315c321848105aa034c0018c650b7a0fc42ed8a9100e24d3c2af8f6481a7190c0018c6507e22fac05386132ece22e445f88d10f7a023c5ba81c72db2032c63180950946316462f93c7023e1d04634401984c6316c00c84a518bd00660478b750c8612d425580bd0c5e1aa41dd800318ca0fc4631976f1126223c44a887710f622ec89987f50c1a006462c87a724b2034c0008c6107c60efc9e083448033000c63283f118c65dbc44a87bb1122215c95d889310ee0254118801884c70fc40478b75038e098c321800318ca0a5c03984ab18c501cebf996010e8e01ca14bc0030b7e3192131c64318ae098c0018c650b7a0a5c62c93c718d2317434d961f093d0a5e201811a84c7000c63283c318c5023e004808e8237315c62c818518b9023e631808f18ae114c25784a50c86317c62e87770d52151c44988d102360b54b20833d18d1046e631808f18ae12bc321877708a6151c44988d110ee129462f86a918ba02ec0e98263052e054cbae811b188212342ba844718c248c463483af2c810a5e62c84af0c86000c03a97ed18ca021c2df97e284c731742528c5f07e2000c632826300d601ec03b813b090602841df42638176074cbae82a31882145414b408f87e201c400183f118c6114c0478c5b18ca0efc0538beb049b5ddca39423f8c8603a42578c56846303a462b839318c631941f884530462316c1d18c5f025e08f6257864284632594731412f8d5250ac0d1846e81d331942e08c6307e231941c9877b08a601c49f2408f98c6023caba83f0811f0fc43bb87710c8631a400bc339002d01a606980cc809f25241164017802e0eec379804f095a05440a4823701d2023c034823101fe46d2027c0170de61b7c25684a702a20bdc0a4808f046e0eec3c0809d009e1cbc513862312dd013e06f8781049a282a00bc0df0f02005c027845b0de9013e06f84ad002e16ac11b84dd0f021bd435886d5077601a404780e9094e0cf411880ff009e0b5c819812f028e3f94129404f895a023c1dd80e900d208c407f934119b21df40278159064e32c200bc3bb095a01a404780e901be005c11b84ad046203fc25383bb12f201c41719033028e4bec79f4231a77e0232100c095010d07f606f85aa80d3023c07480691a72129c6a0833d007e037c3c0832719d2319c6a488fb1a4206161bb800080d303a419e803f011e061419381fd09f6078c03441fd99c61504b4c888f012a204c0f18d370e06130a0c2c0e9067a00fc04784f70a82224495d964d064e037c3c08ce301fe4cdc0c28ce7012a23ec67041e381be1e0447d819a81d30cf401f8719064e03a40f18b9505222e3c0fe8ba32ede225445d87bb1126211c03885c12e8203241e580470b02105401d8573061907f6074833d03c62e54148894f064e2e3c4a5803f011e037c3c08719002e093c5b280a700e203343db87bb2582204c44a85470a821cfc26e823d11d61ce42d5823103ee07f43848151173e328cb859297047e098c94441e3a77e03a619e803f1742023c074880910420b8c1a940e9811e0b8c19e84a717ae0c9c5c98bb1011e037cb378b8b0d6e0bdc95780e91d4d023e19c833d01be1e040478b7d03c6137439c8709193e13ac64941e3867212bc19e808f16fa0c9c6288159066608041e0807101be1e040f18c9f11f64e2c54941e38672023c1938c510666318c1e084af067a2df4100803f01be1c0c178946b03c61cbc1f5975f116e) (ReplayFast.packedGroup 6 0x5c469280e7174a05946ad850f012a006469e850101fe3e14255802e81cf0fec0b88fbf01ce356c2888d251a7a13fc19b869b2c3e486a0b8c3fb035234cc308821900122e940e393c71ab61dbc05484ab28223452098c32703ae05c438a850d026213620ebc2191a4a0c941008ba482630f8c10c83fb035234cc6ad92ef064a2e940e3850d14e60c8426d801910c61efc42e88070ede075c970822307be04c43608d3d2c3e03fc14f43df8a1a2b721edc61312b90a4e800829321d10ae6ad8832b01d109ee2df8e8a84e356c43f68626820f001c13993db04e10056833895709350036255810707b6003426684b506660cc49b0400d87b6041c21384210276053415c801500ee01ec25784a5028e05441ef800d1ce209ec209400d829a04ec252814702a2041c1ed83df0776108421388890982005406a90db000e00e470e93110019104ea8588410e6e4c0c34d952d082629b21ead10d051e404a123cab32089041e0a8808707b6001c1dd8107096a08e412391970c4e20bc9268542848f152426e83d5020e12d49a783db07be12bc255824708762624739424782364cac1234549820e12d41ed83bb11ea046c2a483db11ea12bc25593bf048d152600388f5010e00ec0c6837b105e493411c91970a8756c489b410786660f6c0a384ab000e0eec19882070a521414083453d81765f2229dd20d08fa4152260c4c12a163a642b58eaa8a6f09144614523a4b212d228fd489267a097cb524045808a3872068c3690b8603421b4c5171b1612b41d68d1706d20ba46c843698a3e0eb468b836900f21c3c41288d10efa145c6c584a31b0212b46fb8d908a3f147c6c885bf00f1147e28b84ad1b150eb603c832b0a3e0b5417982ff199236441d686ab0b7e2ac4365824b119a307c60d451f8a2e362c1958c771af6147c2568d908a3f01e436282e70b7e4d7c0de85198d36469a28bc53d0d6614f428b82ab176e0da40e780792c02224495d8d7b06360cac67a964d18ed145e198853d0d65142e0c186f3045d141e12484b48a0b0ccc195956e89e34d3c25a40b384a2066c07f8c6a8007000c05940c18006030203cc00300f107b600181ec86bb000c1ae40b9800602e2046c003011901d60018074821b000c08640d180060342275c00311810106001804089af000c3cb4477800611da26ac0030c2913460019270899f000c8fc44cb80064a62261c003237d12fe0018e848943000c4d1449f80063c9a249c0031cdd123600189788913000c3ea4481800639da23fc003123111e6001968c88db000c4d5446b80065632233c0032631118e00185d688b7000c3c9445580062dfa229c00318a5111e0018d048883000c606443f8006322a21ec0031a6110ce0018dbe883f000c6dd430b80060c2a182c00306090bae00182ea851b000c14643fd80062e8a1fdc0031aad0fde0018d5087e3000c67543ef8006348a1f6c0031a950fae0018c3c84bb000c12e4259800609621e1c00319590ef60018dec8767000c66e43af800629021bcc00314890dde00189c8869b000c4e543458006350a186c00317c90c260018da885f7000c6ac42f18006370216bc0031be50b3ebc386ef05265cf215dc003031e231a151c00312bd0a5e2f2858124fe234a13ac9f1124a43aa137c3f507820b7c96a83f884db124c2b3420b92b6082a0dfd07b22ea06fa131d3bf1ac903766d582fb01ba368a127ccbf06aa1dcc5f3424d8b4e312a123c2e91b5508fe05280cc846b133c461410182022e82101c423007d0226125837880c7022403141afa0660dd450f823508f2333413a40cf856609b406741ad852a40ca0b0d5b125b21fcc9268837115226a433f8e60822f105404341118306538425b40ef86ea0272071d27d02621b0407183110cce21bc722867481c749f409886c105760ef42d1830f2d85034e103852915a1022e2bf80d2805f052400184ad0222051c25181dd237a03bc01788e324d20d343c288f5190e10f4b5494bd191d00be08b8549022203bc8de84ad028e128c0008087035a1154045850f098e1a6c13780e3032600bc8bb40e38d362ac4bc391991ad20b9c635408b822246f425684a30012149c045812b0666405cb9e408b810e000408880ef237a051c251808b059e4a8c20a94bd2be5022e0048527022203bc2518161035e0edc4a980e3011605ca0d6c0010852044407791bd095a051c25181dd087e06d40d6850f040606bc0954203a37a4ada0d7c1470946431c8de84ad022207740cd816114d6380402a8488835b021c01d869b10624ad4643920f23e616cc41d882f06f65aa47008c8e822f044407791bd095a051c25183b30002045c95a81610a1e1a6c643920f23325aa420f82e71ad105860cd8001237a12b408881470946002429390c7025602740c1819282570ccc21e4117822203bc8de84ad028e128c00491d1140602240d683fd07f6158ca03942d0a1e24045589787049610f2088c4a303ba002408b8111095a04dc0d7854902c2119c2b1856b141e1b0c09591d1140626e40b5c32b096904ae2b185f108820fdc77c812a82c3000c8de92b7040612b48de832b02c205ac4da96e109a20452101c4ad037b000c2ed41af895a07740d793f10bb506be25681bd035e128c153832b1966135452c41af840646f40a384a3056223d40cd897f035d080e25691bd028e)) (q (ReplayFast.packedGroup 6 0x6407e932b003d01ee986801880a701ec029833104962d8207ec053003e13d4083833301f9041e00f93bf003101ee074833301d2007c03d84f500a603f61988b8280f708e425a805300f60cc416f407b80ee007c3bd81cf2811014e00f84f7025a0ccc03d801f09ee01dc02981cb0ef6502207cc1db05fe054a029c131003e13dc083864300f6072c03b92db1122231495d888f10264b04449887702ea102c1fa826f07f20564a438dfb267a5b0412f80f901fa4d0c25389ed07ba118402992a48263007c27b831b025b007c995801880f7007c0e5807709ee4b6c44d882b00f604b490f8018825b092c083864307220ccc5fc812d00e212bc5f6407b80f604c41258077003e2fbc19992dd17f101ee00f81cb00ee13dc96d889b105601ec09c824b0032059400c801f09ee4c320b2cca107e904e61998131803e072c03b84f725b6226c415813080f7007c0e5807709ee4b6c44d882b00f60ccc098d3bd003101ee1c8801f00ee13dc0ba82cd00f62fc2096c077003e072c27b92db112a1eec1c8889125764ebc00c810b12ea25c444788130192033404981a106362fa40c093f3122e03e4143410b80da08fa083c01f039601dc27b92db112a22ec08381b1079a042c00c4107803e072c03b84f725b6041c201801f113620ac44a88bb00ee5fdc2df91330fea0064bb1860f0c1a19dc337867b025a4a2419989ce825b0ccc4e94107803e041c00c965b025a041e19981310272041c00c4139acb6007a098c107025b1b1466b8018820f05d400f84f70a52072c03b92db112a22ec1258107079a2fe2083c6c50d3616d206ac6ab05c216fc53f40b38bc21be437e928880f708dc9b04077803e01dc00c833300f60f0a055c3e3084101ee1bb834d05d60c6c19884530d5a115203bd3bf003d0086224819e803f008400c801f19ae01ec010801907820734176877d06b2209c45d80770c8101ee17685c100f501de01083c105da007c00c8cd705ba3124bb881f700ee2fd43088c89095e129c88240778efa184c19488eb044a02aa010c2ed078200841998ca90ede01dc1258bf52d5a01ee2578c7080ef0bb41e08021003e190c1258bf50c26029c1e688bf116a1ef4960906080430f040e3833116f9007e17683c100ee007c0968019039a00845648f670446435a010c01f025a12d411c800106ea00841dd8087082a189c3f6810680ef007c096801f00d600841dd82ed138227141e08019096a1df438786a10f56522c09c807b00ee08e44108c8901420294241881306922df4242816f012a024c6288c9f19021dac9a783a707a2035414382728043007c17683c118e200842e0812d00321df40e687ab13be32240fb80b2825b0bb41e0824b05fe0bcc0b28bf4804331c403883c0803f0bb41e081311e8604b45fa8613004200640e6870f003e2084960821d11d500860968bf5004204c47a182ed078201c46388923095e0596624976b0c8504fe8598930825b092c0988f4305da0f0400c870f00e20dcc11e8c7080430bb409686430eea02ec5be813f0782129464d86a90b7e1b4464988d711aa207c45d8021254e011c6448bf5093a327c7898201190104fe1e081311e8601c46384131992604c409f812d206504fe0008375001a31c417680f508fa129c18385c10036469ca8a919c8263003463882ed0c8616f40a3801b232904b62578c710782051c0388f42822300347a1410b84960e42073c1bb156a0b42059cfe1021902461ce848e80eb031420b95d880bf4f1c02f405180a2001a02fc78524d2143c255802f0946042c03a80b32f72024402f90d11ec2088c088826a81671e1425580b30216128c934802f0a1e1cdc073412b81fe0a32085c4ad016601d419c87851f7e02e409583bb010e128c934802f0a1e04c404a8b7b17a616f408594df0306501c95b8267059d042ec14810b025904c625180b906723efc1ff831f065a0c642de86a912260ccc18e412b81663efc04384ab027e0df2073c8f5256e152c0728495130615ac83840e59456240c00340b383ba1e142a6850f00ea0ce47df84ad094612ac01780b30122537c085805f2e360392059c1bd03361cdc07380b318d637bc6b440e783fe001a072c19b0166358c6b0844920a101d619c878500ea12b42519269095650bc4a1809d02561e14255942f00ea49a42518943013a143c0a8802f06723efc95b8eaf2e7a0f8c39b89f10329012e10c8a4d14920fec25980e71aa607443bd81311ab605c45d2946309fa223c44888132576231469e829f04720394676854525aa245c37d81651bf63a1c99e85e5117a56c42fd87230126036413f87f10fde19cc1438d330ffe227c0258fe10aae1644acc40e5853e34f40988d5b07f6039c6a98171174a518c44a88bb11222314449880708b61dec1908a7300321a6cb0f825f128a03fc1b7829b01ca0d2c28d8046853f0fec607821901ce354c0b88ba528ce34f20b8c3fb01ce04cc04781311ab6354c0e888f31122231469e8325114633b2098c0e71aa608641fd813102e22e949f08cab1a660f8c22f417186720fec0738d530ef600640b881551a7a075e07f933082e304c41fd80e71aa6086449393cb07c634cc13f84f71a7904c60738d53011e0cf45d2832707f61dec10c88a519d9039e0738ba502e234940988ced07f608640b28d5b067204c467683fb0432) (q (ReplayFast.packedGroup 6 0x3f626e84e3084634da077c01f080603bc27989eb09f60cf45cd40ef839e022c2df92db2746224444a85fd0bee4aec3dd810b035a022c2df81cf00e6022c03d82e700320cdc2df97630ef603bc2df94f90c1e38140e783bb12962e6c33784a5073a04bc5ce40efa8ca068432a40e3822e0002057c3210031029631e85ff03d63dac5d3408b80f6129404583fd067a0fec1a286a901160ff405c801f07ee0c140e7807b05f63bcc05d81d305aa11b4006975c811702e400f83fb06f20ebc1fb830500f6022c00c80a505f61ab419083f0814b01ec00f83f707f602e403b808b860a073c173867d2d9212941a2407b897e007c03d80d50032029423c82e7015e0fdc51c8a3d0202344406380712d5a265c6058d2f1fc207dcbf487e90fce1f943de88d511724474045863c815f029403d81cf01aa006417384bf01c6073c17380af2c1e224cb2c80b881c701cc03c408b85ce19041f387470c1a183c04586ca814b345425f807b01aa006400f8d53039e0fec3bd899700e25ab46078d33014a02b40e9804b1a9a0cf4192845b1ab633b468084e302be5fec7f083e30d16038c31840a5809635341fd877b039e29245d28eb51d9e210c91b95452746224405280930e8a4aec44e81570ecd035603d84bf003e0cdc01f80d51aa60fec0258a491a2a2e943bd96ad132e353475a8071181e34cc7678843246e55149d18f6b0c5e02f444980a50146024c3a28847284622741f187670bf21114228883b072620bc46983c681ab007c19b803f00f612fc06a8d1100f201ccbfa81151801035600f8337007e01ec25f807101de2e8407e839301aa0bbc1908ce907ee01c41e488451096211c40988730f7e22e4066905b008e068c3a3848f1a8249f412f8e8681ab0e4c00f83f7097e32e442480d481fb007c0778337007e01ec23c83f7132e34bcb56934f181503be03d8071037a26ec1c9960f1126211c077961480f7086403d8337060a007c1198371007e58044478891112a4aec46288bb14fa0c8419c83a505220c143bd840703d610dc07e407b84320dc400f8233060a12fc0de801905ce01ec10c801905ce0dc405bc0ad232901ee01f80ae803f017c2558185016e002400f807103d60c7414884ad037a086433b84a304aa047c46788c5056e0e941908019025a0b9c07f827b02920dba00fc4ad00be12ac1b48d0b00122e542818371030a3454088811b0bfe177400f84a32266300400c8d0d11720454468807a822312ac25f81bd00be0da46858009172a140c0c2876f06e201f420181111a1e1be40ad851d00024f6c86a41118a1a481205bc4ad0956044405b8d14822312ac0c2800106ea06ec0bc84ab00122e5402f8369030a1dd425f81bd0946342c68686770a061aa436488d710f2207c0888d0f035207820ddc4ab016f06ec0008375037a128c04e90a31aba3be405b850683c360a408d41bb895612fc0de8f6482f30dc403e8d1515b23422067c4b50472016e96c913e80b306f40048307082250bc1c794c3151205e40dc855d02c6016402d89ef0ae228b400c80cf02e611d423d850d24210616255807903760fbc0c280b8837706ec1f681a9087a143418284ab00f201c402f82fb001212b41fe81bd097e128c1a280b9072a140c8f590a31edd06ee05c84ad00be0bec27484b309560fec25f876d0cee128c1a28467293a1aa4217410787fa2e9c5cc8107173d06c67f18223031106b620a800083570cdc00c4107820e10d20cac3a309e105fe33c867d1bb505c607f836e82d303fc33e834f0d9d059620e81ab0d79003e157800f1c51058e4f8829282b30064bfc8499142a094c1428168801f017c39993ed0b1e1b4c15e8363001e14aca0a862f076904e608989bf1cb504d613a90ad035a46a2098c2b1025b017c256869a82270acc117801880c710e403141118d5210c2083c4ed117d01de19c801880a70cac00c401f91ee17fc4738e3c8033007c004801f00be12b434d805300320f0cb0f84ab037a124c9064019803e017c256869b0c8616fc00c961f241a12ac0de401980020dd400f805f00ee006425688e30d3607843c884ab09460da40de91531c7e0272029c01f00ee0064256864300a602e45bd87750956071c6368135017101ee354964080ef007c255807b00ee335a03dc01f095a014c0e68351003e017c3218041092654cc41288290fca1ef403d8071116e08b40fb84b51fc210fc328948b01af182c089407b803e017c020864300a6073403c8ab102c5014e0298077895a007a029c07700f6014c32182eb003e017c1fa8391068e184c06b831b07f219d437d896b07ad035e1ad805280f7190c17583dd00ee035c1c840778496014e00c8643003e017c1fa805309220ffcb0f801905d6007c02f83f50ede058a029c009003f014c1ff807b096a007c029899e803f01ec029809f066204b405380770c26007c0e7877b2d5a041c5bb87fb117e23ac95287f50c82087410d8b730c860bd4088412d803e073c03b877b311d041e00f889728c6041a03dc24b00f5041e0298b7a80f70064083807b09ba014c0988b7b067a04b2098c053003e4ebc27d84e51932078c648412d88460fca083c6430032007c66b974e80f7007c125807a81fb1bec07e93fd29464b5495586a70d4a4a7a07ec8130ef64ff437d94892946115c96a871f25ea193c0bf405380a6) (ReplayFast.packedGroup 6 0x12c23f801314ee4dc4026888f10f65b2c00284a708ce4fd49e088950f76027c0408071095e342a040c3e325c24964694407ba83655d47028e6307d2024c1cf404d809611fc00f8029007e004c53b9371111e21ec00281eb03660a44b65831d094e095a01bc04d29d500a60398013009611fc0148037023625a4000853f111e225443d87bb117601ec18282fb07da073c038807d019a10240d0935480f75d042ff841500fa07aa01bc029003e05d4009804b080600dc24f845d062e5dbc2e08071112622541df88470f7622ec05183cb00fa3114ba04037880600a40ba8013009611fc29f8893112a211c43b87bb117600dc1f68d4f036628cc51a85c100f6073c0388997021601f4af383bf28e60f2c3a3860f014600ec4c2940127ce1eb422683a0806f012c23f853f111e21ec01b8197039e08dc0f580ab26a900de201802902ea00dc043407d80e2032201bc04b08fe14fc44a87bb111e21ec4498847006e0c1417d80710df24b84066843d0142068405380a32ff612f422083e30c5e11141c983c9078a16ec314898508e2378a01bc04b08fe14fc44a88bb111e21ec2e097412bce184401b8407080207ac04d807b0f5a20ec88b85b30972113c18e40378b82579c30686110a7e225445d80471126211c03883bf0796068405197fb28021b84a7f4029803e05d4009804b08fe0dc403e85171e46343c37c8029080600da03dc5b70bf618f201bc001010e06341d58081010a5fea014cf2300f2046c2ff8521240d004e025802900e600dc0e7807100f2145c009832519be1bec09989630235004e03881cf08fe01e42a393f5112a22ec44888c52576223c4098893100e145c50c8a1700da01bc5ca801319be0c84539801904be342c4a2867f01fe011c112829a802713f448b933d25aa52240098dfa806f007c039804b060a07ac1b885c1006e00fc14895e70116184c308811b01220e2201bc325066e0e9400c937f063900a600284af096a012c23f80372aea073c01485471126225442388bb017a2e541fe8b990b8251cc31783cb014a0e4c03d811a817b00dc025847f039e151c44a87bb019a02840b381330236038c4fd8f66806f00a40f58291096a059c01b85150a7900de00f804b006e0c1411885ff001a3d9a01bc30506e2170401b811b0bfe13e4b694037860a145410180bd2bcd00a6014808b006e046a05ec61101233c4c1c1408b83d60c1496e804a806f012c01481eb28c6225445d8305003e031c25a8f130706184449087d3063a0c142d881eb0bf608e4a318893100e101c01b83a5064229cc00c825f0cfe03fc14e8221053500de96a8999012237ea014c04b08fe55d400f80c70a8e00a444a811b0f76033405380371a6a3c4c6084037800a12bc00f80c7009611fc2a388950f7603340d080c90216224495d80290116000402584fd012611fc1b2857b017a170450b837b1a1620bc01b8df4817b012c1d786ad01720fc419081d70031022e02584fd000a11fc00f80c70a8e22543dd80cd014e00a408d9575011602f4684800127ca0e4c03d40bd818e151c44a87bb019a068c050889310ee00a408d8ab707264f9403c95e70e8e123c2538d0c812319cc94f408b8c1653e421e862f088101ee1ba80050842109c04e84c71315012e00f8005009601cc1fb8d110b8208cc03880c7002e35543b789971a5e5ab46058d112eee08cc00b8d55018e0fdc1e488451096211c43987bf1172033491f81a30e8e123c2844073895e0012025c01f0201001600f80050466012c0e381008097007c0028101000a007c0458d530b7e34e451c823300f60eec0258d410d5203bc21480bd0fea44cc1e680470c1a183c605807311ae21e43de881f021612746a48f13046217f404a81990196112c0d1809080e7007c002808b1aa634e40258d410d5211e42df8072817b1aa423c85bf017903be35484790b7e34bc72180bd91722344039cdf70d920b9c33b801906723552025c4a500f50016045877b00f600140258a49149a08640e88d3d1a9a137c9b7888f27ea21ec60780730b6e16c40778129094a3514478844919da067c1c980b31a6602f492b898f07c612ec5d240b38892137c9b788950f76042c45d888f10f621643bd92e1283609fc1f2977500de0214059849d097a05749f340ef811601ec0028d3d0432012c6a684df26de224c43b80ee80e708640258d4d09be4dbc44a88bb111e21ec44988771c0a011c69980bd00e603be65e84a50aea3512039c04b1a9a04a42528d4511e21274676898f1749001604585bf000a0c740778a3100e6224c44a88d11176044407e81ea822319dc2ff8639219d03f6002831d01de28c444892bb067a0c9c14883a5084a01da077c4f509ee07ac19e829080e7022c08d8073070618442df853280e70c7403d84f1032a12d41c982551e2606cc12b84df1495001604585bf00f603bc08d80fd000a2e6c0398d3f09fa518c1ed8e05111e027c694887b24b23c4c1f193c11a6d01ce04581cf0b7e01cc1738076800b16fc1dd976f2fe65d8c44a860d0c1e19dc33d866f117644cc0889289000a4a04000411186ca000207ec11b039e16fc07e976f00e65fccbb1889505ce183430786770cf619bc45d8019067644cc52a8a51251103f60e7877b067a0c9469f8ce301fa4dc4702888f27ea34a443d809f24b23c4c1f1946b1a6d)))) (q (q (ReplayFast.packedGroup 6 0x22ec41287e5039a06f4004807b009e0a0411c81dd00e600d402581f713be011c115806d060e016496c80cf072e452c239901c80f70eec02f85c101a2120412e8ca110521ef445b8073a69e10ca026c0050012017c1dd804d01a20cac03984c300060dba039c005009a005c2e080f500e601ea026c04d029201340398005077607740de832b049602047c196f2810304c4004832b06360064a28839923f501ee004805f04ba0b5c18683b301720cac18d8503038e006440d844680e70014004832b00d304a4179824b063605da026c00500be0eec0de804d05e60cac027c0190d36058c4f3404d8656001400b800900be00640268de517b205c46e5404d800a017c34d8017077606f4026853b0001013634d8019017233546f0824b241a587430982d90246598c0fc86af101e175445d923f0569005e002800900be0eec0de85c3002e0134195801905ce11ac05c869b234e05440a48f7720b201c4095404d800a005c027824b094600241dd832b00320b9c2e1805f037a01a433c804c80d32dc45ed8613027d013e3ba8017000a017c1dd81bd009e01c40e38ad92d5a0cac125801900e60b9c61484a3186e1aa4498813f11ae182c43c87bd00d101ce00c82e706b601be096827a809f005c2e1800500be0eec0de832b04960064173804f071a01bc25181ee80df0064173877500be271c16588e305e64b9c20791a6809f005c002832b0032170c02f83bb037a19e41ad8518809b1a6c9064037839a0d6407988290bfe17d43de80c9228e255486a4017809a001425a8017006e004c3bc85c30012017c174824f104a20a441387e50f7a22ec027826503ee3f8410881cd0095013600981c9000a12d400b80370ef20d6441287e5009a07dc027406d8372066a027c2e92fd1013600981c90ef20d6441388bb10521ef441288d10b8627dc02f8fe100960e1c174890d065d012e32080d7019900de00987790b86002402f81ed05d20d5c4ef8825105207dc46887bd009622dc7f0803705e1012e174805f006e096200bc0130ef2170c002800900be005c0f6807105d20d5c12c882511a200de48680b8802f001403880130b860ba49ea84a300be2094468893103de243418c4005800a00dc00982e92e9e001401b8017007e12d400982e92a66012c1b9830a8097004c01f82e92a6620a43de84790b8601c445b863f13be02840fb8fe10492107c7478bc8806f0eec01b80050b860d6c0de9194807b299c8cf4037800a0b9c0294017866200142e183bb037a005c05b4005800a12d401b85c1007a012c027833308b2071c0268c3b231237c2027c0370b82013caa281cb0a821d1430586130a72223c44a82e510f61eec0388081223a0efc1c98c210142111455b83e3113230e2027c0370b820eec0de840d06fe01c40e380cd0f72211c1e583c906ea0e4c04e404d89ee579c309809e809709f45b797f517c100f6002803c806f0ef41f5825d014e01c40e780cd0f76225419984d6800b00141de824b009500161dd8037047206f400282d5049639c40098cd705c6005c2e081f700960dfc5f0832100e2340c9e180f3276a209441487450fca1ef4a36822b25b201f2025d3bf0025011e038807d04564b6479840378496004c0e881cd06fd00162e080370496001201bc77d06ae56dc2b7882506fe36f43f28071009d00a616a82f905de0354abd84d1066a36246238cc28043483c77e82951e2d007e6099068802f004c17181aa8027007c009833d007e012c00b83050522580419c8327112200641d292bb084a0c7200bc01f0026001419e803f009600a401b8017004213942a0889125760ce400c8157266e0c9c44a87bb111e21ec42c815b008e28a467180b91a520d0c381946b2c6e1dec731842d00f5008625983fd129e5dbc1df846f064e223c037806d171e2b545cd881310f658dc3b5845111f1005e00b84e1004100de0258013067a00a401b81a10966007c01f8327009a0ff45c7877b0a461c0c56a83e32ff50136009804b067a00a401b801f007e13942a0888f112221ec95d804b09ca007c19e803f06720c9c00c9337008f148c4748ce2806f02a421e8b990ef60ce4c1d801901fe34a2014c01f0026001419e803f009600a400b80df0f0200dc47d870902365db426e80218a8222543dd80cb012a008201bc017010900a60028013002e007c19e803f00960684042801701be1e0447d870902365db426e854111224aeca4f8021895e2e52009c04d009611fc00f8029007e004c53b9371000a00dc17d8a5514a22e9c6a78d3f0042129c6a34021912a1eec08588bb111e21ec24e84bb0042011c37e85eb0b6e16c42e080b3073900de0148013003e012c23f803f14ee4dc4002804d006e0fb49fa8c0900e64d3c1f68393010202162578d0e810301c4a394073802600a41f6804d009611fc00f803f1a5a265c0398d0e806f0134025847f003e00a401f801314ee4dc444a88bb0f76223c43d8859000a02041fe894b1736022c1f18085020e2e64a0d95752eea381473183e900de00da045c4b90892129c5ce4085807e4dc41fe93f524b22d92040c6f9009a012c23f801f005200fc0098a7726e222543dd8891118a4aec447887b10b200149e096cb07c6129c23393f501024eb44a28451145e301c00c807b1a560214672899908ea4cf2042d8092205020600f8029007e) (q (ReplayFast.packedGroup 6 0x1b46ea85670f023ae4089406d800a1342001c4ad000501a60a6814702a20194000800d060e104402084b5046e0a04739805d146e09040d3833713f60c840b980691f6a132455d4069a7b6384c00281af018612b413640659ce608dc02084b500260b8c1108065001a006402584a71df260a404e93da80cb08e402d406389521a6a020c35b001a0c1c029828100c616b410b8221115a40cc14a828900820194336911080cb014c1408041001a0c1c04495612605018e0a3800d00a60a040319033052a0a240329157030645b2032c30700ca12349c24065a34e0c6caae4063801a0c1c029828104260a0c14789f103060d84809902b146e13bc0db405ba3ae016c7e34061845a5cbc02a405985a60c0202ac35327aa07b2026c1450035012e25a800502290106125802a8077092c01740158662012c195824b009a010400a82372e0a04740e0803b06ca020c125804d0e5200bc00c814713de046407d80ff11f21a4c1d581fb0b820f5483b404d805652aa025c32b06360ccc3c6824b06be467c298852d009611dc36b895b2e11012e8cf84ad12ee034a020c35b128100f637d851f0cd64bd201bc017206500c68009013042a3bea017c4b506b612d4195802f030612d40ed802b002e044c01889bf0636396a018c00d0636110a017c02f02d600c200ac49b002a088410990f28063006425a83330662005c018878d095a0c6c04f803701fe082c4f7403796e22d8c9bf8b6c806300dc00c84b506660cc40028bfb183201e460d803105b201ba01bc017096a076c006930b007900c65fd8c19182e306c5b382d92c4500be25a832b005704a400b892306465f840068307005609341c5402b8636122a012ce0b080900461ec820d09aa52bc0d28025050252bc342922309aa08340c1811306422684008858724f61f843e2825f0b5a537c201802f010e00c4aca91430b0e49ec3f087b30fb649340158f5325b2531ca64871b2912206445d92a680630754819402f8d0a415c10694af03061a1426a80250502488c0898321134200442c3927b0fc21f14aca920080231a14012828109aa52bc0088f171f3e41e4801908d21ba020c1b5847520d500460c194af0b1a00bc0088f10805f15fca578685244608340128281005e3e3c7bc8f8b1f3224540f485e506d611d432680db0d8a042403095670f8100bea57868524460834012828109aa3fec2bf802f21a20dac23a80db006207a404190a501b611d41b589150d8a04241e787c120de1e52018d067211200c4a70841b210500be2bf871d082e05ec3168573210d00962c68463041a1a140c181130aca16640128311131606f2012c59b12f6052a00bc017004a12b425584a3037a3be45084025805e009402080bb2596052411b8017006e15642b185a10b52167420c804b14be10aa025c56500320154022402f804a01040da802f01764b2c6cc8237002e129425784210872018c26089e5304e092c51f982f08b5009602080bb2596366400b804b094a009421c94fb0771012e02080bb1b32005c012843929f64912012c041002e06d40a480bb005e00640128731236208ea020c0bb005e137411b801914060554020852903160ccc01f869d256e066c04792e3277e4aec18488232789010601781430176280c0708237084213240208524805f02ec96580bb005e08dc00b8019084e23d4128804b0e6205240cd804d2466016425380df2ff20eda02cc01904a2066c0268149002e12c434d8497066602fc9c082da809b12942578505011e4d0406e404b846e23d4213819b0292005c0a38019047646c404b402f895608dc213802e806b031403a80b12179005e4e180bb006a4b2c25781430292006400b81830b3e4cb42448065199608ea020c3270a26611a00bc147006a0f8400b80410482016425a4041829200d40a383d9233d00d611b8143026e052405d8041006a167c02581bc806b01040a480bb259600d4034804d00da07f42b486d5041d01b6036824b067d01b69658a750f1a12d2026c149008200d4256804d00d202ec18d8327055601b41878a03048212d2036c0191e820e6a034c0bb2596037cbfc820f268655b41878ab5140500d60a4804101764b2c01a812d0d360154258820f064e5b0a01ac04d00f201040a381490176006402c806900be0c9c25896c3196600d40fa867d00cd01a60208059009a051c0a48ab1202e00d202cc0bb2596092c0348208809b010404e8143026e052405d859f000a012e55a86ed25965e0c09083148083010450881bd091a5dc4adc4047896a06f4199811906d219fc0d24041829200645088183047500de52f9670806b07147a140178176050c72e4005802e128c0024017802e051c1dd804d096a06f45238268802f011c002805f009a004c020803505aa0d5441487bd096a08e400b8009077606f47128a4700f600dc038807d1eea3c54798926125b1011e002805f009a004c020803505aa0d5441388bb10521ef441287e5096a005c00483bb00d6291c03d8037045a073445b81f71fc2012c2194035809a004c25a8017000a00241dd8a4700f600dc0388034806f097413e89f7269e0e1201ac0050012005c02684b500260eec523807b00be010411c81bd2eca20a43de80c9006a0254186803717cd00d61dd8017009a12d45238013000a017c020976510521ef406488b7104e) (ReplayFast.packedGroup 6 0x7e00082810046408c48e8ebd003e189c38c882f067e4934446401f8002008c811891d1d7a1054b4d400f8016003c1ad8281018212d48d7824109560b14161814f144e0d74441400f86b6002c14091af058a0afc25a8205048203042528017029e230c11b800100660a04024816d02de0cfc01389830e32247401a8ebd204601fc14b400b8032054417c800a800f0004092800680170b5400c8337002601544128339055e0ab415084b505de0bf4002801f0016128c155802880171f949118239148e003c01281f7043a002c2f64025800201e440687e5045216fc6bf8cc6803f000400c82fd000a053c1778339055e0ab425a823905aa1294255823706ba007cb8596fb0bda09c44ac401f800a12d43d482410486010c42992148017000493c90e72116020c005400f8002488c76982271e2e3c147728f031e16079c02b80d906ce0a1a005c001045243a484d900121160db4862400180160a0400080848017010400580110002060ca6e883124f61f6c926801902d608e401c800f003e4f6c70980250009007e0088001008201a2007c0010082018410f80731f65002e000800b0031000600f8019055a0abc0078011041a0eec000935b00a24f6a007c35b096a08e400f8019055a010491182af0af249ec3ed924d00ca090419b8339001e0bf4002823700b64f6c9ad80990062485411a852680b30a0400b401f8502005c02c8011033a007a02cc23700f60d6c25a8239002607c40f98281001e1bacaa1812d000a0c04018826300b255bc10284a8806301040d84021855a006200fc021209a24741ad9059096a0a2c11c807500c5003e020805d29ba00c400783bb080601b414093db003e060c418806b24f501b601880850031017600784af002200c4020807d233e0174140800b865603a4005405d8022006402e807100de503c34d82430c6901960208064806300c4007840307760a049ed800080cb2564b8595b10bd900c601886f300621bac032405980822564b8f970b2a2217b2018c4030032016408682390062067400b8063804241348118ebd123a416414581611ef900c6007806500c605240184063867a55ba018c0190806003c1dd805900ca0d6c2558301021a08e400982d500aa00fc41487bd00620814031403183e201040f289592e3e5c2c2f680310bca48a42a7836501ee042c14340658032052403d4059801e0e04008801906b60434180812900b2005c03d40598602389439984c514a60162007c0870502003c2018041065612d411c800b0022060ca6e883124f61f6c3f0924d106e0194709837b050212d411c800b0306123404480258042044c0209343004a1ea425392fb0325002e0208141001601b2044c4b504720a0402081bd009601b60368f42810f0064007808580fa005c02e4081894e291a03ec0410442088c7a1400f841a043411c84030082003c14082ad055e488c2bc927b0fb6493411b807d05fa001203ed3db00b5003e086801700fa550c007842680fb006403dc0210082061c1119094801f1bac0074075b01e3df202ec021045e060c02e4073a26a56c48c0407180421d7439e406f80421a6ca078733067a278c4be4021846e0082036c0410282088c8d292d9227100c6020803080b70104030822300b5010e05c83e103e900c6018822322e100e624484af0919008601082a7002d008601080bf054a00e401081830552197cae68019017e19ac02081a500860d7c1b08621058e0b240e180e7002a3b0a021c041028200cc00984b506820b8c11c8f4320665cf411191a52272010c2f29229010601c407f8278807300840c1801e804b0104b784021804a0d6c0378013068212d411c85ad00ea0eec01c82a1003201b40c7807f004208540394075804a0834037407380e641646e98f7b202a05848034073852a3eac897804321e901be012803905420064020806d00de088c03940218082008476888ed105e4934ad88ee9052a3cca039c031052a06fa037c041254649840df82172bd63b9a01cc039004901b61ad82a100dd00e61ad82a1003200e41118215096a091c0ec806c80df0304725817d141101b688d8295201500e60208eef052a3d62012c00700720eec03680411c2e4f6c9ad87e100de121c41b821f004a01ccc0d903480db010430289f1026a088c81982951f7a3a540364073ad021cd4269406f83124ac4c0d8ef680d71f6c926806480d301a49514039808200e430289f1206604d414a80eb00d63ef2036c043227501ae74a90330082088c7d181c5037a44ec0218a9b1b85018676c8f572b623cb201cc019008200cc4188ecb0fb61f84926883700ca018410f90332e7a57ac1bd80390389018641880411e860884035818900c23954c1480390ddd01ae020803313520dec77b800501e219a43a14069843e5cf2032c065043e3ecc8c082b9226901960208ed91eae0ae4796401f8082007a01cc065022e01044d495eb2d520ec401c40658082077a030d2b73036039202ecdb11bd10106020814700350106032800d060e05440208237028e40cc0348019052a0a2402e85710a6a5a4405f97710d3501760a3903302760c1c25a801300d607dc02e8a3704822a2c4fd806d00de0024001806080df0004b9e801300de00140d780b927760232037c427150d01b625a824103ee40cc00984dd03220c4cabd80610006))) (q (ReplayFast.packedGroup 5 0x54a4107919e800300340a3800f00a6001c0748019046e129c03780008033003c029800d0176004c25680770016001c057801e801f003405d8007037a001407a800b00a602bc03b80410026012c1b4805500ae012402188290996130c33b871d0fa2072499e8cf2801b0034005800700a6004c0078011037a060c253801d277e0232007c0530026006403b80af035600340058007001e129c0378237013a007e01f807906d20aac95493c5265620a4410882319de1f4440988c50079003e009800500e20da402b84d12c0e132a006c05301d2002c00384ad000a01c4012400b80160834003c00f000e12bc006833300a601a401c803b00560112006c00d0042007c03b80af0356003c0088007095e12ac011803f01ea004c07484eb005e20a450180730fa20554103818104a10086007800700220eec0188049030639e4013401f801e060c009800f000e12bc00884ab094a007401293bf08d1001e1ad800f009a001c02c8020800f003c05a800f0de6001c6d284ab007e003c2448013033a0b5400883bb01d21284019801f104a20a412f80630582201c44b80350576230c01184b700b6066c21389292432289c0bf4007801e067400883bb00ba001a007c00d001e334200bc281002d006611c816b0031011e11c8046807b00f400c402b850208e401540038502000a01bc281006d012e0258018809f0a04027407d850204b203dc28102b101d61408138805f00bc502801880e7041400c4071805e045400c406f948e00ba036c2811cb501ae140844280d30a040874067847252aa032c23914cd018e14095cc80030004ae0406185024b9a02ec2a10031016e122802e80af00048554051850209da024c0012159010e00090ae80830ac400c403580020a62018c2e30025009e0008013096a0b8c11c90ad20fe3e3c130909f2b621fb408140258002429200ec00109ce044a005c15106b6003c00580ad00f200240e980bb05aa0074151823728520304120813d0dd61bc40fa819102c90076007800b0002002405682d500260074a14882503ee133c70a40178d3614ba005c00b0502005c000800f004a009c1518237010242c2013c005004b003c005828105aa08dc0198025004e0a8c17b801300621e0406f8327003e59cc29b89948063000402a8825100e0da41558f212af619fcad48bb0805303fc0fa402780020094007807900160b5426792a903ea05a40334025846e00cc007800b00be128c256800105020cfc181869b1562007c87590bf211e3e842328f1d25d9008e0008eae801f00340118331001d008e0058281002e003c11b8049285212d48d78241040a0ea2007c00f2851) (q (ReplayFast.packedGroup 3 0x4c02c82370046098c0168726800b001400180010016001c02c84a7137e0024074802b06660c6c07c81db00da08dc03a850b00f5002603782690022060c00c400580060004005800700b2129c11b8005023200740c18014800b03a4037801b0139000e000800b000e06f4002800d00be002402c804f0006005a006c005000e00340de8001001605340078333066200ec0158067000e0eb402c831b170e1c4c03584fd022601842b0400d8002016400381bd0019006612d95ee801b0034005930b0002001c007803b03b600ac032919e801f00c42678056801b002c4df8001000e01f40ee90cd0226054c07681270aca) (ReplayFast.packedGroup 2 0x612b40048007000a000c000800b001a00ec01580151f76011a006c013000e001403c80010016003495482e3005200da006c00100120164005832503a65d741e94009800612b40038307000600040058009063600ec015801500a2060c0a381128013001400380010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35454 : (runProg 6 (evenMask 217) (s35454,get4 s35454 0) p35454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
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
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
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
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h76 h82 h84 h86 h88 h94 h104 h106 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35454 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3560,(R Z7050 u82 82),(R u1 Z4 1)⟩,⟨(R u20 Z926 20),Z4470,(R (R (R Z7821 u40 40) u104 104) u118 118),(R u20 Z926 20)⟩,⟨Z1923,Z5454,Z1923,Z1923⟩,⟨(R Z2775 u22 22),Z5984,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z199 1),Z3738,(R (R Z7193 u82 82) u85 85),(R u1 Z199 1)⟩,⟨Z1288,Z4616,Z1288,Z1288⟩,⟨Z2189,Z5555,Z2189,Z2189⟩,⟨Z2986,Z6448,Z2986,Z2986⟩⟩,⟨⟨Z479,Z3950,Z7331,Z479⟩,⟨(R Z1442 u84 84),Z4815,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2366,Z5700,Z2366,Z2366⟩,⟨(R u63 Z3139 63),(R Z6748 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4332,(R Z7650 u118 118),(R Z694 u30 30)⟩,⟨Z1750,Z5113,Z1750,Z1750⟩,⟨(R u49 Z2547 49),Z5778,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3291 127),(R (R (R Z6894 u40 40) u70 70) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,Z7095,(R u65 Z28 65)⟩,⟨(R u20 Z985 20),Z4519,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5479,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2837 127),(R (R (R Z6076 u40 40) u70 70) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,Z3769,(R Z7229 u82 82),Z300⟩,⟨(R u94 Z1315 94),(R Z4658 u106 106),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u108 Z2274 108),Z5579,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3017 u106 106),(R (R Z6544 u40 40) u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z530 15),Z4008,(R (R (R Z7381 u40 40) u104 104) u118 118),(R u15 Z530 15)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z4852 u106 106),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R Z2395 u106 106),Z5721,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3199 u30 30),Z6769,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z732 15),Z4362,Z7682,(R u15 Z732 15)⟩,⟨Z1791,Z5144,Z1791,Z1791⟩,⟨(R u113 Z2632 113),(R Z5801 u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3325,(R (R Z6916 u70 70) u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,Z7131,(R u1 Z45 1)⟩,⟨(R u88 Z1161 88),Z4541,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2027 u104 104),Z5510,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6174 u82 82) u85 85),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z3832,(R Z7257 u82 82),Z353⟩,⟨Z1371,Z4692,Z1371,Z1371⟩,⟨Z2326,(R Z5610 u106 106),Z2326,Z2326⟩,⟨(R u127 Z3063 127),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4134,(R (R (R Z7454 u40 40) u85 85) u104 104),(R u76 Z603 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4876 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2476 u40 40) u44 44),Z5739,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3235 63),Z6820,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4405,(R (R Z7748 u40 40) u104 104),(R u79 Z754 79)⟩,⟨Z1828,Z5161,Z1828,Z1828⟩,⟨(R u20 Z2666 20),Z5836,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3412,(R (R (R Z6994 u40 40) u70 70) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,Z7169,(R u65 Z126 65)⟩,⟨Z1236,Z4568,Z1236,Z1236⟩,⟨(R Z2130 u106 106),Z5537,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2952 113),Z6248,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R Z7287 u82 82),(R u65 Z434 65)⟩,⟨(R u20 Z1403 20),Z4732,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2350,Z5654,Z2350,Z2350⟩,⟨Z3108,(R (R Z6729 u70 70) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z645 79),Z4172,Z7602,(R u79 Z645 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5088,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2529 113),Z5755,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3258 127),(R (R Z6863 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4434,(R (R Z7778 u40 40) u104 104),(R u79 Z794 79)⟩,⟨(R Z1867 u104 104),Z5188,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2705 49),(R Z5852 u106 106),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3495,(R Z7026 u70 70),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,Z7055,(R u1 Z12 1)⟩,⟨(R Z964 u84 84),(R Z4486 u106 106),(R (R Z7829 u40 40) u104 104),(R Z964 u84 84)⟩,⟨Z1931,Z5459,Z1931,Z1931⟩,⟨(R Z2779 u22 22),(R (R Z6003 u40 40) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3745,(R (R Z7198 u82 82) u85 85),(R u65 Z233 65)⟩,⟨Z1296,Z4628,Z1296,Z1296⟩,⟨(R Z2210 u44 44),Z5562,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2990,(R (R Z6467 u40 40) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R Z483 u12 12),Z3980,Z7337,(R Z483 u12 12)⟩,⟨(R Z1468 u30 30),Z4820,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2370,Z5709,Z2370,Z2370⟩,⟨(R u127 Z3153 127),(R Z6754 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4341 u106 106),Z7657,(R u94 Z703 94)⟩,⟨(R Z1759 u106 106),Z5118,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2551 49),Z5784,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3295 127),(R (R Z6901 u70 70) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,Z7101,(R u65 Z32 65)⟩,⟨(R (R u20 Z992 20) u24 24),(R Z4525 u106 106),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1977,Z5487,Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R Z6098 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3810,(R Z7234 u82 82),(R u15 Z309 15)⟩,⟨(R u94 Z1321 94),(R Z4662 u106 106),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u108 Z2285 108),Z5583,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3024 63),(R (R Z6575 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4020,Z7394,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u94 Z1536 94),Z4856,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2400 u106 106),(R Z5725 u106 106),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R Z3203 u30 30),(R Z6777 u118 118),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z742 79),Z4372,(R Z7687 u118 118),(R u79 Z742 79)⟩,⟨Z1799,Z5148,Z1799,Z1799⟩,⟨(R u113 Z2636 113),Z5811,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3341,(R Z6929 u70 70),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3656,(R (R Z7138 u40 40) u104 104),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1181 u85 85),Z4545,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2084,Z5517,Z2084,Z2084⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6196 u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3849,(R Z7264 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨Z1382,Z4708,Z1382,Z1382⟩,⟨Z2330,Z5616,Z2330,Z2330⟩,⟨(R Z3092 u44 44),(R (R Z6651 u40 40) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4142,(R (R (R Z7473 u40 40) u85 85) u104 104),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4884 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u108 Z2492 108),Z5743,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3244 63),Z6826,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4409,(R (R Z7753 u40 40) u104 104),(R u15 Z761 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5168,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2681,(R Z5840 u106 106),Z2681,Z2681⟩,⟨Z3451,(R (R Z6999 u70 70) u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R Z7175 u82 82),(R u65 Z130 65)⟩,⟨Z1259,Z4586,Z1259,Z1259⟩,⟨Z2135,Z5541,Z2135,Z2135⟩,⟨(R u113 Z2958 113),Z6283,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3879,(R Z7291 u82 82),(R u65 Z446 65)⟩,⟨(R u20 Z1412 20),Z4760,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2354,Z5659,Z2354,Z2354⟩,⟨Z3112,(R Z6733 u85 85),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z656 79),Z4180,(R (R Z7615 u40 40) u104 104),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5093,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2533 113),Z5759,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3263 127),(R (R Z6868 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4442 u106 106),Z7786,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1886,Z5419,Z1886,Z1886⟩,⟨(R u49 Z2713 49),Z5866,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3514,(R (R Z7034 u70 70) u118 118),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,Z7064,(R u65 Z20 65)⟩,⟨Z969,Z4500,Z7837,Z969⟩,⟨Z1941,Z5463,Z1941,Z1941⟩,⟨(R u63 Z2814 63),(R Z6030 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z256,Z3759,(R Z7215 u82 82),Z256⟩,⟨Z1303,Z4638,Z1303,Z1303⟩,⟨(R u108 Z2217 108),(R Z5567 u106 106),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3002,Z6482,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z488 76),Z3995,Z7342,(R u76 Z488 76)⟩,⟨(R u94 Z1480 94),Z4824,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2378,Z5713,Z2378,Z2378⟩,⟨(R u127 Z3164 127),(R Z6758 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4346,(R (R Z7667 u40 40) u104 104),(R u94 Z713 94)⟩,⟨(R Z1763 u106 106),Z5128,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2594,Z5788,Z2594,Z2594⟩,⟨(R u127 Z3300 127),(R (R Z6907 u70 70) u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,Z7108,(R u1 Z37 1)⟩,⟨Z1038,Z4532,Z1038,Z1038⟩,⟨(R Z1999 u40 40),(R Z5491 u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2855,Z6122,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z334 79),Z3817,(R Z7248 u82 82),(R u79 Z334 79)⟩,⟨(R u94 Z1333 94),(R Z4668 u106 106),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u108 (R Z2289 u106 106) 108),Z5594,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨(R u127 Z3045 127),Z6628,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4032,(R (R (R Z7416 u40 40) u85 85) u104 104),(R u79 Z557 79)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z4861 u106 106),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5729,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3215,(R Z6790 u85 85),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z746 79),Z4378,Z7737,(R u79 Z746 79)⟩,⟨Z1812,Z5153,Z1812,Z1812⟩,⟨(R u20 Z2654 20),Z5816,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3376,(R (R Z6969 u70 70) u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,(R (R Z7152 u40 40) u104 104),(R u1 Z92 1)⟩,⟨(R u88 Z1217 88),Z4549,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2090,Z5528,Z2090,Z2090⟩,⟨(R u49 Z2926 49),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3860,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u88 Z385 88)⟩,⟨Z1392,Z4716,Z1392,Z1392⟩,⟨Z2340,(R Z5633 u106 106),Z2340,Z2340⟩,⟨(R Z3096 u44 44),(R Z6713 u70 70),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4148,Z7568,(R u108 (R u76 Z611 76) 108)⟩,⟨Z1606,(R Z4888 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2511 49),Z5747,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),Z6842,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4418,Z7763,(R u15 Z768 15)⟩,⟨Z1848,(R Z5175 u106 106),Z1848,Z1848⟩,⟨Z2690,(R Z5844 u106 106),Z2690,Z2690⟩,⟨Z3456,(R Z7012 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3713,(R Z7180 u82 82),(R u20 Z160 20)⟩,⟨Z1265,(R Z4593 u106 106),Z1265,Z1265⟩,⟨Z2144,Z5547,Z2144,Z2144⟩,⟨Z2969,(R Z6312 u85 85),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z452 65),Z3883,(R (R (R Z7300 u40 40) u85 85) u104 104),(R u65 Z452 65)⟩,⟨Z1424,Z4766,Z1424,Z1424⟩,⟨Z2358,Z5669,Z2358,Z2358⟩,⟨(R u108 Z3116 108),Z6739,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4313,Z7631,(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5101,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),Z5766,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3267 63),(R Z6879 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u20 Z878 20),Z4452,(R (R (R Z7801 u40 40) u104 104) u118 118),(R u20 Z878 20)⟩,⟨Z1899,Z5423,Z1899,Z1899⟩,⟨(R u113 Z2738 113),Z5871,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3522,(R (R Z7038 u82 82) u85 85),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R Z7069 u85 85),(R u65 Z24 65)⟩,⟨(R u20 Z978 20),Z4515,Z7850,(R u20 Z978 20)⟩,⟨(R Z1946 u40 40),Z5471,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2823 63),(R Z6056 u70 70),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z270 u22 22),Z3763,(R Z7223 u82 82),(R Z270 u22 22)⟩,⟨(R Z1310 u30 30),Z4648,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u108 Z2224 108),(R Z5571 u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3013,Z6492,Z3013,Z3013⟩⟩,⟨⟨(R Z510 u106 106),Z4002,Z7359,(R Z510 u106 106)⟩,⟨(R u94 Z1527 94),(R Z4842 u106 106),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2388,Z5717,Z2388,Z2388⟩,⟨Z3177,(R Z6763 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z727 15),Z4354,(R (R Z7672 u40 40) u104 104),(R u15 Z727 15)⟩,⟨Z1786,Z5140,Z1786,Z1786⟩,⟨(R u113 Z2621 113),(R Z5797 u106 106),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3319,(R (R Z6911 u70 70) u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,Z7115,(R u1 Z41 1)⟩,⟨Z1129,Z4537,Z1129,Z1129⟩,⟨Z2016,Z5501,Z2016,Z2016⟩,⟨(R Z2880 u40 40),(R (R Z6144 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3828,(R Z7253 u82 82),(R u79 Z343 79)⟩,⟨Z1362,Z4680,Z1362,Z1362⟩,⟨Z2316,Z5604,Z2316,Z2316⟩,⟨(R u127 Z3056 127),(R (R Z6640 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4042,(R Z7431 u85 85),(R u76 Z599 76)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z4866,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5734 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3224 u118 118),(R (R Z6811 u40 40) u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4394 u106 106),Z7742,(R u79 Z750 79)⟩,⟨Z1817,Z5157,Z1817,Z1817⟩,⟨(R u20 Z2662 20),(R Z5821 u106 106),(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3394,(R Z6979 u70 70),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R (R Z7157 u40 40) u104 104),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4556,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2107,Z5533,Z2107,Z2107⟩,⟨(R u113 Z2940 113),(R Z6222 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3864,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u1 Z414 1)⟩,⟨(R u20 Z1396 20),Z4724,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2345,Z5647,Z2345,Z2345⟩,⟨Z3101,(R Z6721 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z621 15),Z4160,Z7588,(R u15 Z621 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z4900,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2525 113),Z5751,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),Z6847,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4424,Z7767,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u108 Z1858 108),Z5181,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2697 u84 84),(R Z5848 u106 106),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3467,(R (R (R Z7018 u40 40) u70 70) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3722,(R (R Z7186 u82 82) u118 118),(R u76 Z178 76)⟩,⟨Z1283,Z4606,Z1283,Z1283⟩,⟨Z2154,Z5551,Z2154,Z2154⟩,⟨Z2978,Z6412,Z2978,Z2978⟩⟩,⟨⟨Z466,Z3923,(R (R Z7325 u40 40) u104 104),Z466⟩,⟨(R u76 Z1432 76),Z4811,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2362,(R Z5688 u106 106),Z2362,Z2362⟩,⟨(R u63 Z3127 63),Z6744,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z682,Z4318,(R (R Z7645 u40 40) u104 104),Z682⟩,⟨Z1733,Z5106,Z1733,Z1733⟩,⟨(R u49 Z2543 49),(R Z5772 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),(R (R Z6884 u70 70) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u20 Z922 20),Z4460,(R Z7813 u118 118),(R u20 Z922 20)⟩,⟨Z1918,Z5430,Z1918,Z1918⟩,⟨Z2761,(R Z5964 u82 82),Z2761,Z2761⟩,⟨Z3539,(R Z7045 u82 82),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3561,(R (R Z7051 u82 82) u118 118),(R u1 Z5 1)⟩,⟨Z937,Z4476,(R (R Z7822 u40 40) u104 104),Z937⟩,⟨Z1924,Z5455,Z1924,Z1924⟩,⟨(R Z2776 u22 22),Z5992,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,(R (R Z7194 u82 82) u85 85),(R u1 Z200 1)⟩,⟨Z1290,Z4620,Z1290,Z1290⟩,⟨Z2203,Z5556,Z2203,Z2203⟩,⟨Z2987,Z6456,Z2987,Z2987⟩⟩,⟨⟨(R Z480 u12 12),Z3954,Z7333,(R Z480 u12 12)⟩,⟨Z1447,Z4816,Z1447,Z1447⟩,⟨Z2367,Z5703,Z2367,Z2367⟩,⟨(R u63 Z3140 63),(R (R Z6749 u82 82) u85 85),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4334,Z7651,(R Z695 u30 30)⟩,⟨Z1751,Z5114,Z1751,Z1751⟩,⟨(R u49 Z2548 49),Z5780,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3292 127),(R Z6895 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,Z7097,(R u65 Z29 65)⟩,⟨(R u20 Z986 20),Z4520,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z5481 u106 106),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2840 127),(R Z6078 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3771,(R Z7230 u82 82),(R u15 Z302 15)⟩,⟨Z1317,(R Z4659 u106 106),Z1317,Z1317⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5580,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3018,Z6548,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z531 15),Z4012,(R (R Z7382 u40 40) u104 104),(R u15 Z531 15)⟩,⟨(R u94 Z1533 94),Z4853,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2396 u106 106),Z5722,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R Z3200 u30 30),Z6770,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z735 15),Z4366,Z7684,(R u15 Z735 15)⟩,⟨Z1796,Z5145,Z1796,Z1796⟩,⟨(R u113 Z2633 113),Z5803,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3326,(R Z6919 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,Z7133,(R u65 Z63 65)⟩,⟨(R u88 Z1162 88),Z4542,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2028 u104 104),Z5511,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6184 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z354,Z3842,(R (R (R Z7258 u40 40) u82 82) u104 104),Z354⟩,⟨Z1375,Z4696,Z1375,Z1375⟩,⟨Z2327,Z5613,Z2327,Z2327⟩,⟨Z3068,(R (R (R Z6648 u40 40) u104 104) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4136,(R (R (R Z7468 u40 40) u85 85) u104 104),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4881,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2477 u44 44),Z5740,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3237 63),(R (R Z6822 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4406,(R (R Z7750 u40 40) u104 104),(R u79 Z757 79)⟩,⟨Z1834,Z5162,Z1834,Z1834⟩,⟨(R u20 Z2667 20),Z5837,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3417,(R Z6995 u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,Z7171,(R u65 Z127 65)⟩,⟨Z1242,Z4572,Z1242,Z1242⟩,⟨(R Z2131 u106 106),Z5538,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2953 113),Z6256,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3875,(R (R Z7288 u82 82) u118 118),(R u65 Z437 65)⟩,⟨(R u20 Z1405 20),Z4754,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2351,(R Z5656 u106 106),Z2351,Z2351⟩,⟨(R u108 Z3109 108),(R Z6730 u70 70),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4174,Z7604,(R u79 Z646 79)⟩,⟨Z1659,Z5090,Z1659,Z1659⟩,⟨(R u113 Z2530 113),Z5756,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),(R (R Z6865 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z811,Z4436,(R (R Z7779 u40 40) u104 104),Z811⟩,⟨Z1871,Z5189,Z1871,Z1871⟩,⟨(R u49 Z2706 49),Z5859,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3496,(R Z7031 u70 70),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3574,Z7058,(R u1 Z16 1)⟩,⟨(R Z965 u84 84),(R Z4488 u106 106),(R (R (R Z7830 u40 40) u104 104) u118 118),(R Z965 u84 84)⟩,⟨Z1932,Z5460,Z1932,Z1932⟩,⟨Z2806,(R (R Z6004 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3746,(R (R Z7199 u82 82) u85 85),(R u65 Z238 65)⟩,⟨Z1297,Z4632,Z1297,Z1297⟩,⟨(R Z2211 u44 44),Z5563,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2991,(R (R Z6468 u40 40) u104 104),Z2991,Z2991⟩⟩,⟨⟨Z484,Z3990,Z7339,Z484⟩,⟨(R Z1470 u30 30),Z4821,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2372,(R Z5710 u106 106),Z2372,Z2372⟩,⟨(R u127 Z3154 127),(R Z6755 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z704,(R Z4342 u106 106),Z7659,Z704⟩,⟨(R Z1760 u106 106),Z5123,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2569 113),Z5785,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3296 127),(R (R (R Z6902 u70 70) u82 82) u85 85),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,Z7104,(R u65 Z34 65)⟩,⟨(R (R u20 Z993 20) u24 24),(R Z4526 u106 106),(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨Z1989,(R Z5488 u106 106),Z1989,Z1989⟩,⟨(R u127 Z2849 127),(R Z6102 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3813,(R Z7235 u82 82),(R u15 Z320 15)⟩,⟨Z1324,(R Z4663 u106 106),Z1324,Z1324⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5584,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u63 Z3025 63),(R (R Z6576 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4022 u106 106),(R Z7395 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z4857,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2401,Z5726,Z2401,Z2401⟩,⟨Z3209,Z6778,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z743 79),Z4374,Z7733,(R u79 Z743 79)⟩,⟨Z1800,Z5149,Z1800,Z1800⟩,⟨Z2645,Z5812,Z2645,Z2645⟩,⟨Z3352,(R Z6931 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3660,Z7142,Z88⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4546,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2086,Z5519,Z2086,Z2086⟩,⟨Z2912,(R Z6200 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3854,(R (R (R Z7265 u40 40) u82 82) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1388,Z4710,Z1388,Z1388⟩,⟨Z2331,(R Z5618 u106 106),Z2331,Z2331⟩,⟨Z3093,(R (R Z6652 u40 40) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z608 76),Z4145,(R Z7476 u85 85),(R u76 Z608 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4885 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u108 Z2493 108),Z5744,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3247 63),Z6828,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4411,Z7755,(R u15 Z762 15)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5172 u106 106),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2684,(R Z5841 u106 106),Z2684,Z2684⟩,⟨Z3452,(R Z7000 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3704,(R Z7176 u82 82),Z141⟩,⟨Z1260,Z4588,Z1260,Z1260⟩,⟨Z2141,Z5542,Z2141,Z2141⟩,⟨Z2965,Z6291,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R (R Z7292 u82 82) u118 118),(R u65 Z447 65)⟩,⟨(R Z1417 u12 12),(R Z4761 u106 106),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2355,Z5660,Z2355,Z2355⟩,⟨(R u108 Z3113 108),Z6735,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4182,(R (R (R Z7616 u40 40) u104 104) u118 118),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5095 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),Z5760,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3264,Z6870,Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4444 u106 106),Z7791,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1893,Z5420,Z1893,Z1893⟩,⟨(R u49 Z2717 49),Z5868,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3515,(R Z7035 u70 70),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,Z7065,(R u65 Z21 65)⟩,⟨(R u20 Z972 20),Z4502,Z7839,(R u20 Z972 20)⟩,⟨Z1942,Z5464,Z1942,Z1942⟩,⟨(R u63 Z2815 63),(R (R Z6036 u70 70) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z258,Z3760,(R Z7217 u82 82),Z258⟩,⟨Z1304,Z4640,Z1304,Z1304⟩,⟨(R u108 Z2218 108),(R Z5568 u106 106),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3004,(R Z6488 u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u76 Z496 76),Z3996,Z7353,(R u76 Z496 76)⟩,⟨(R u94 Z1483 94),Z4825,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2382,Z5714,Z2382,Z2382⟩,⟨(R u127 Z3165 127),(R Z6760 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4348,(R (R Z7669 u40 40) u104 104),(R u94 Z716 94)⟩,⟨Z1765,Z5134,Z1765,Z1765⟩,⟨(R u49 Z2597 49),(R Z5789 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3316,(R (R Z6908 u70 70) u82 82),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R (R Z7111 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R Z1045 u22 22),Z4533,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2001 u40 40),(R Z5492 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2859,Z6124,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),Z3823,(R Z7249 u82 82),(R u79 Z335 79)⟩,⟨(R Z1338 u82 82),(R Z4670 u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2295,Z5598,Z2295,Z2295⟩,⟨(R u127 Z3049 127),(R (R Z6631 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4034,(R Z7422 u85 85),(R u76 Z593 76)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z4863,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5730,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3216 94),(R Z6792 u85 85),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z747 79),Z4379,(R Z7739 u118 118),(R u79 Z747 79)⟩,⟨Z1813,Z5154,Z1813,Z1813⟩,⟨(R u20 Z2656 20),(R Z5818 u106 106),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3378,(R Z6972 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3668,(R (R Z7154 u40 40) u104 104),(R u1 Z101 1)⟩,⟨(R u88 Z1218 88),Z4550,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2099,Z5529,Z2099,Z2099⟩,⟨(R u49 Z2927 49),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3861,(R (R (R Z7274 u40 40) u82 82) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1393,Z4718,Z1393,Z1393⟩,⟨Z2342,(R Z5634 u106 106),Z2342,Z2342⟩,⟨(R Z3097 u44 44),(R (R Z6714 u70 70) u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u76 Z612 76),Z4152,(R (R Z7571 u40 40) u104 104),(R u76 Z612 76)⟩,⟨(R (R Z1627 u24 24) u30 30),Z4893,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2518 49),Z5748,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3251 127),Z6844,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4419,(R Z7764 u118 118),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u108 Z1852 108),(R Z5176 u106 106),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2694,(R Z5845 u106 106),Z2694,Z2694⟩,⟨Z3458,(R (R Z7014 u70 70) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3716,(R (R (R Z7181 u40 40) u82 82) u104 104),(R Z163 u12 12)⟩,⟨Z1273,(R Z4596 u106 106),Z1273,Z1273⟩,⟨Z2145,Z5548,Z2145,Z2145⟩,⟨Z2971,(R (R (R Z6322 u40 40) u85 85) u104 104),Z2971,Z2971⟩⟩,⟨⟨Z455,Z3884,(R Z7304 u85 85),Z455⟩,⟨(R u76 Z1426 76),Z4799,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2359,Z5670,Z2359,Z2359⟩,⟨(R u108 Z3117 108),Z6740,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z669,Z4314,(R Z7632 u118 118),Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5102,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),(R Z5769 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3268 63),Z6880,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u20 Z879 20),Z4454,(R (R Z7802 u40 40) u104 104),(R u20 Z879 20)⟩,⟨Z1901,(R Z5424 u106 106),Z1901,Z1901⟩,⟨(R u113 Z2743 113),Z5872,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3524,(R Z7041 u82 82),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R (R (R Z7075 u40 40) u85 85) u104 104),(R u65 Z25 65)⟩,⟨(R u20 Z979 20),Z4516,(R Z7851 u118 118),(R u20 Z979 20)⟩,⟨Z1955,Z5472,Z1955,Z1955⟩,⟨(R u63 Z2824 63),(R Z6062 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z271 u22 22),Z3764,(R Z7224 u82 82),(R Z271 u22 22)⟩,⟨(R Z1311 u30 30),(R Z4652 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2229,Z5573,Z2229,Z2229⟩,⟨(R Z3014 u106 106),Z6540,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z512,Z4005,Z7361,Z512⟩,⟨(R u94 (R u86 Z1528 86) 94),Z4849,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2389,(R Z5718 u106 106),Z2389,Z2389⟩,⟨Z3188,(R Z6764 u85 85),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z728 15),Z4356,Z7674,(R u15 Z728 15)⟩,⟨Z1787,(R Z5141 u106 106),Z1787,Z1787⟩,⟨(R u113 Z2622 113),(R Z5798 u106 106),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3320,(R (R Z6913 u70 70) u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7117,(R u1 Z42 1)⟩,⟨(R Z1150 u24 24),Z4538,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2019,Z5504,Z2019,Z2019⟩,⟨(R Z2881 u24 24),Z6148,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z344 79),Z3829,(R Z7254 u82 82),(R u79 Z344 79)⟩,⟨Z1364,Z4684,Z1364,Z1364⟩,⟨Z2317,Z5605,Z2317,Z2317⟩,⟨(R u127 Z3057 127),(R (R Z6643 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4046,(R Z7433 u85 85),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u94 Z1545 94),Z4867,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5735 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3232 63),Z6815,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4396 u106 106),Z7744,(R u79 Z751 79)⟩,⟨Z1818,(R Z5158 u106 106),Z1818,Z1818⟩,⟨(R u20 Z2663 20),Z5832,(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨Z3395,(R (R Z6980 u70 70) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,Z7159,(R u65 Z116 65)⟩,⟨(R u88 Z1228 88),Z4560,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2108,Z5534,Z2108,Z2108⟩,⟨(R u113 Z2943 113),(R (R Z6226 u82 82) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3866,(R Z7279 u82 82),(R u1 Z415 1)⟩,⟨Z1398,Z4726,Z1398,Z1398⟩,⟨Z2347,Z5648,Z2347,Z2347⟩,⟨(R u108 Z3105 108),(R (R (R Z6724 u40 40) u70 70) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4162 u106 106),(R (R Z7590 u40 40) u104 104),(R u15 Z622 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z4901,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2526 113),Z5752,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3255 127),(R (R Z6849 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4426,(R Z7768 u118 118),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u108 Z1859 108),Z5182,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2698 u84 84),(R Z5849 u106 106),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3488,(R (R (R Z7019 u40 40) u70 70) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3733,(R Z7187 u82 82),(R u76 Z182 76)⟩,⟨Z1285,Z4608,Z1285,Z1285⟩,⟨Z2155,(R Z5552 u106 106),Z2155,Z2155⟩,⟨Z2979,(R (R Z6423 u40 40) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z469,Z3931,Z7328,Z469⟩,⟨Z1433,Z4812,Z1433,Z1433⟩,⟨Z2363,(R Z5689 u106 106),Z2363,Z2363⟩,⟨(R u63 Z3128 63),Z6745,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z689,Z4320,Z7646,Z689⟩,⟨Z1735,(R Z5108 u106 106),Z1735,Z1735⟩,⟨(R u49 Z2544 49),(R Z5773 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3272 63),(R Z6885 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u20 Z923 20),Z4462,(R Z7817 u118 118),(R u20 Z923 20)⟩,⟨Z1919,Z5433,Z1919,Z1919⟩,⟨Z2764,Z5968,Z2764,Z2764⟩,⟨Z3542,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,(R Z7052 u82 82),(R u1 Z6 1)⟩,⟨Z960,Z4480,(R (R Z7827 u40 40) u104 104),Z960⟩,⟨Z1929,(R Z5457 u106 106),Z1929,Z1929⟩,⟨(R Z2777 u22 22),Z5996,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3741,(R (R (R (R Z7195 u40 40) u82 82) u85 85) u104 104),(R u1 Z201 1)⟩,⟨Z1291,(R Z4622 u106 106),Z1291,Z1291⟩,⟨Z2204,Z5557,Z2204,Z2204⟩,⟨Z2988,Z6460,Z2988,Z2988⟩⟩,⟨⟨(R Z481 u12 12),Z3970,Z7334,(R Z481 u12 12)⟩,⟨Z1464,Z4817,Z1464,Z1464⟩,⟨Z2368,Z5705,Z2368,Z2368⟩,⟨(R u127 Z3151 127),(R Z6751 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4336,(R (R Z7653 u40 40) u104 104),(R Z696 u30 30)⟩,⟨Z1754,Z5116,Z1754,Z1754⟩,⟨(R u49 Z2549 49),Z5781,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3293 127),(R Z6897 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,Z7098,(R u65 Z30 65)⟩,⟨(R u20 Z990 20),Z4522,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5484,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u127 Z2841 127),(R Z6086 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3773,(R (R (R Z7231 u40 40) u82 82) u104 104),(R u15 Z305 15)⟩,⟨Z1318,(R Z4660 u106 106),Z1318,Z1318⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5581,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u63 Z3019 63),(R Z6564 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4014,Z7387,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z4854,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R Z2397 u106 106),Z5723,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3201 u30 30),(R (R Z6772 u40 40) u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z739 15),Z4368,(R Z7685 u118 118),(R u15 Z739 15)⟩,⟨Z1797,Z5146,Z1797,Z1797⟩,⟨(R u113 Z2634 113),Z5807,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3327,(R Z6920 u70 70),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,Z7134,(R u65 Z65 65)⟩,⟨(R u88 Z1165 88),Z4543,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2029,Z5512,Z2029,Z2029⟩,⟨(R u88 Z2892 88),(R Z6186 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z364,Z3847,(R Z7262 u82 82),Z364⟩,⟨Z1376,Z4700,Z1376,Z1376⟩,⟨Z2328,Z5614,Z2328,Z2328⟩,⟨Z3071,(R (R Z6649 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z605 76),Z4138,(R (R (R Z7470 u40 40) u85 85) u104 104),(R u76 Z605 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4882,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2478 u40 40),Z5741,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3238 63),Z6823,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z758,Z4407,(R (R Z7751 u40 40) u104 104),Z758⟩,⟨(R (R Z1840 u40 40) u44 44),Z5163,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2678,(R Z5838 u106 106),Z2678,Z2678⟩,⟨Z3418,(R Z6997 u70 70),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,(R Z7172 u118 118),(R u65 Z128 65)⟩,⟨Z1247,Z4576,Z1247,Z1247⟩,⟨(R Z2133 u106 106),Z5539,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2955 113),(R (R Z6266 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3876,(R Z7289 u82 82),(R u65 Z440 65)⟩,⟨Z1407,Z4757,Z1407,Z1407⟩,⟨Z2352,Z5657,Z2352,Z2352⟩,⟨Z3110,(R Z6731 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z647 79),Z4176,(R (R Z7612 u40 40) u104 104),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5091,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),Z5757,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),(R (R Z6866 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4438,(R (R (R Z7780 u40 40) u104 104) u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1873,Z5190,Z1873,Z1873⟩,⟨(R u49 Z2707 49),Z5862,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3510,(R (R Z7032 u70 70) u118 118),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R (R Z7061 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),Z4492,(R (R Z7831 u40 40) u104 104),(R Z966 u84 84)⟩,⟨Z1933,Z5461,Z1933,Z1933⟩,⟨(R u63 Z2808 63),Z6008,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3756,(R (R (R Z7200 u82 82) u85 85) u118 118),(R (R Z244 u70 70) u85 85)⟩,⟨Z1298,Z4634,Z1298,Z1298⟩,⟨(R Z2212 u44 44),Z5564,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2992,Z6470,Z2992,Z2992⟩⟩,⟨⟨(R Z485 u12 12),Z3992,Z7340,(R Z485 u12 12)⟩,⟨(R Z1471 u30 30),Z4822,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2376,Z5711,Z2376,Z2376⟩,⟨(R u127 Z3162 127),(R Z6756 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4343 u106 106),(R Z7665 u118 118),(R u94 Z707 94)⟩,⟨Z1761,Z5125,Z1761,Z1761⟩,⟨(R u113 Z2570 113),Z5786,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3297 127),(R (R Z6904 u70 70) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z7105 u118 118),Z35⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4528 u106 106),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1990,(R Z5489 u106 106),Z1990,Z1990⟩,⟨(R u127 Z2850 127),(R Z6104 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3814,(R (R Z7236 u82 82) u118 118),(R u79 Z328 79)⟩,⟨(R u94 Z1326 94),(R Z4664 u106 106),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5585,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u63 Z3036 63),(R (R Z6603 u40 40) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4024 u106 106),Z7396,(R u79 Z550 79)⟩,⟨(R u94 Z1538 94),Z4858,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5727,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3210 94),(R Z6783 u85 85),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z744 79),Z4376,(R (R Z7734 u40 40) u104 104),(R u79 Z744 79)⟩,⟨Z1808,(R Z5150 u106 106),Z1808,Z1808⟩,⟨Z2647,Z5813,Z2647,Z2647⟩,⟨Z3372,(R Z6959 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,Z7144,(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4547,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2087,Z5521,Z2087,Z2087⟩,⟨(R u49 Z2920 49),(R (R (R Z6205 u40 40) u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3858,(R Z7269 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1389,Z4712,Z1389,Z1389⟩,⟨Z2338,Z5621,Z2338,Z2338⟩,⟨(R Z3094 u44 44),Z6672,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4146,(R Z7485 u85 85),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4886 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2504 u104 104),Z5745,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3248 127),Z6839,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4412,Z7756,(R u15 Z766 15)⟩,⟨(R u108 Z1846 108),(R Z5173 u106 106),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2685,(R Z5842 u106 106),Z2685,Z2685⟩,⟨Z3454,(R (R (R Z7002 u40 40) u70 70) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3706,(R Z7178 u82 82),(R u20 Z147 20)⟩,⟨Z1262,Z4590,Z1262,Z1262⟩,⟨Z2142,(R Z5544 u106 106),Z2142,Z2142⟩,⟨Z2966,Z6292,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z449 65),Z3881,(R Z7294 u85 85),(R u65 Z449 65)⟩,⟨Z1421,Z4764,Z1421,Z1421⟩,⟨Z2356,Z5661,Z2356,Z2356⟩,⟨(R u108 Z3114 108),Z6736,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4186,(R (R Z7617 u40 40) u104 104),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5098,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),(R Z5761 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3265 63),Z6873,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4448,(R (R Z7797 u40 40) u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1894,Z5421,Z1894,Z1894⟩,⟨(R u49 Z2718 49),Z5869,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3517,(R (R Z7036 u70 70) u118 118),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R Z7066 u118 118),(R u65 Z22 65)⟩,⟨(R u20 Z973 20),Z4512,Z7841,(R u20 Z973 20)⟩,⟨Z1943,(R Z5466 u106 106),Z1943,Z1943⟩,⟨(R u63 Z2820 63),(R Z6050 u70 70),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z262,Z3761,(R Z7218 u82 82),Z262⟩,⟨Z1308,Z4642,Z1308,Z1308⟩,⟨(R u108 Z2219 108),(R Z5569 u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3006,Z6489,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z497 76),Z3998,(R (R Z7355 u40 40) u104 104),(R u76 Z497 76)⟩,⟨Z1492,Z4837,Z1492,Z1492⟩,⟨Z2383,Z5715,Z2383,Z2383⟩,⟨(R u127 Z3166 127),(R Z6761 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4350,(R (R Z7670 u40 40) u104 104),(R Z719 u70 70)⟩,⟨Z1770,Z5138,Z1770,Z1770⟩,⟨(R u49 Z2598 49),Z5792,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3317,(R (R Z6909 u70 70) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,Z7112,(R u1 Z39 1)⟩,⟨(R Z1046 u22 22),Z4535,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2002 u40 40),(R Z5493 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2860,(R (R Z6142 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z340 79),Z3826,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u79 Z340 79)⟩,⟨Z1341,(R Z4672 u106 106),Z1341,Z1341⟩,⟨Z2300,Z5599,Z2300,Z2300⟩,⟨(R u127 Z3050 127),(R (R Z6632 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4036,(R Z7424 u85 85),(R u76 Z594 76)⟩,⟨(R u94 Z1542 94),Z4864,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5731,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3219 94),Z6808,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z748 79),Z4384,Z7740,(R u79 Z748 79)⟩,⟨Z1814,Z5155,Z1814,Z1814⟩,⟨Z2658,(R Z5819 u106 106),Z2658,Z2658⟩,⟨Z3380,(R Z6974 u70 70),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3670,(R (R Z7155 u40 40) u104 104),(R u1 Z103 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4551,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2104,Z5530,Z2104,Z2104⟩,⟨(R u49 Z2929 49),(R Z6212 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z406,Z3862,(R (R (R Z7275 u40 40) u82 82) u104 104),Z406⟩,⟨Z1394,Z4720,Z1394,Z1394⟩,⟨Z2343,(R Z5636 u106 106),Z2343,Z2343⟩,⟨Z3099,(R Z6715 u70 70),Z3099,Z3099⟩⟩,⟨⟨Z618,Z4156,Z7574,Z618⟩,⟨(R (R Z1628 u24 24) u30 30),Z4898,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2522 49),Z5749,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3252 127),Z6845,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4420,Z7765,(R u79 Z786 79)⟩,⟨(R u108 Z1853 108),(R Z5177 u106 106),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2695 u84 84),(R Z5846 u106 106),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3460,(R Z7015 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3718,(R Z7184 u82 82),(R u76 Z172 76)⟩,⟨Z1280,Z4600,Z1280,Z1280⟩,⟨Z2146,Z5549,Z2146,Z2146⟩,⟨Z2976,(R (R (R Z6323 u40 40) u85 85) u104 104),Z2976,Z2976⟩⟩,⟨⟨Z459,Z3885,(R Z7306 u85 85),Z459⟩,⟨Z1427,Z4802,Z1427,Z1427⟩,⟨Z2360,Z5671,Z2360,Z2360⟩,⟨Z3119,(R (R Z6741 u40 40) u104 104),Z3119,Z3119⟩⟩,⟨⟨Z671,Z4315,Z7643,Z671⟩,⟨Z1712,Z5104,Z1712,Z1712⟩,⟨Z2541,(R Z5770 u106 106),Z2541,Z2541⟩,⟨(R u63 Z3269 63),(R Z6881 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z889 u22 22),Z4456,Z7804,(R Z889 u22 22)⟩,⟨Z1906,Z5427,Z1906,Z1906⟩,⟨Z2755,Z5906,Z2755,Z2755⟩,⟨Z3525,(R Z7043 u82 82),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R Z7079 u85 85),(R u65 Z26 65)⟩,⟨(R u20 Z980 20),Z4517,(R Z7852 u118 118),(R u20 Z980 20)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5474 u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u63 Z2826 63),(R Z6064 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z272 u22 22),Z3765,(R (R Z7225 u82 82) u118 118),(R Z272 u22 22)⟩,⟨(R Z1313 u30 30),(R Z4656 u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2241,Z5575,Z2241,Z2241⟩,⟨(R Z3015 u106 106),(R (R Z6542 u40 40) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z525 15),Z4006,Z7367,(R u15 Z525 15)⟩,⟨(R u94 Z1529 94),Z4850,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2390,Z5719,Z2390,Z2390⟩,⟨Z3194,Z6766,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z730 15),Z4358,Z7675,(R u15 Z730 15)⟩,⟨Z1788,Z5142,Z1788,Z1788⟩,⟨(R u113 Z2623 113),(R Z5799 u106 106),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3321,(R (R Z6914 u70 70) u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,Z7128,(R u1 Z43 1)⟩,⟨(R Z1153 u24 24),Z4539,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2024 u104 104),Z5506,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6168,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3830,(R (R Z7255 u82 82) u118 118),(R u79 Z346 79)⟩,⟨Z1366,Z4686,Z1366,Z1366⟩,⟨Z2318,Z5606,Z2318,Z2318⟩,⟨(R u127 Z3061 127),(R (R Z6644 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4130,(R (R (R Z7446 u40 40) u85 85) u104 104),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z4869 u106 106),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2454,(R Z5736 u106 106),Z2454,Z2454⟩,⟨(R u63 Z3233 63),Z6817,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4398,(R Z7746 u118 118),(R u79 Z752 79)⟩,⟨Z1821,Z5159,Z1821,Z1821⟩,⟨Z2664,Z5833,Z2664,Z2664⟩,⟨Z3397,(R Z6981 u70 70),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,Z7160,(R u65 Z117 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4561 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2109,(R Z5535 u106 106),Z2109,Z2109⟩,⟨(R u113 Z2946 113),(R Z6230 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3868,(R (R Z7281 u82 82) u118 118),(R u1 Z424 1)⟩,⟨(R u20 Z1399 20),Z4728,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2348,Z5650,Z2348,Z2348⟩,⟨Z3106,(R Z6727 u70 70),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z631 15),(R Z4164 u106 106),Z7594,(R u15 Z631 15)⟩,⟨(R u94 Z1645 94),Z4902,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2527 113),Z5753,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3256 127),(R (R Z6856 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4430,(R (R Z7769 u40 40) u104 104),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1860,Z5183,Z1860,Z1860⟩,⟨(R Z2699 u84 84),(R Z5850 u106 106),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3491,(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3735,(R (R Z7189 u82 82) u85 85),(R u76 Z185 76)⟩,⟨Z1286,Z4610,Z1286,Z1286⟩,⟨Z2156,Z5553,Z2156,Z2156⟩,⟨Z2981,(R (R Z6424 u40 40) u104 104),Z2981,Z2981⟩⟩,⟨⟨Z477,(R Z3946 u106 106),Z7329,Z477⟩,⟨(R u76 Z1436 76),Z4813,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2364,(R Z5690 u106 106),Z2364,Z2364⟩,⟨(R u63 Z3136 63),(R Z6746 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4322,Z7648,(R Z692 u30 30)⟩,⟨Z1736,Z5111,Z1736,Z1736⟩,⟨(R u49 Z2545 49),Z5776,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3273 63),(R Z6888 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u20 Z924 20),Z4466,(R (R Z7819 u40 40) u104 104),(R u20 Z924 20)⟩,⟨Z1920,(R Z5436 u106 106),Z1920,Z1920⟩,⟨Z2765,Z5980,Z2765,Z2765⟩,⟨Z3553,(R Z7047 u82 82),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,(R Z7053 u85 85),(R u1 Z8 1)⟩,⟨Z961,Z4484,(R (R (R Z7828 u40 40) u104 104) u118 118),Z961⟩,⟨Z1930,Z5458,Z1930,Z1930⟩,⟨(R Z2778 u22 22),(R (R Z6002 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z213 1),Z3742,(R (R Z7196 u82 82) u85 85),(R u1 Z213 1)⟩,⟨Z1292,(R Z4624 u106 106),Z1292,Z1292⟩,⟨Z2205,Z5558,Z2205,Z2205⟩,⟨Z2989,(R (R Z6466 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R Z482 u12 12),Z3978,(R (R Z7336 u40 40) u104 104),(R Z482 u12 12)⟩,⟨Z1465,(R Z4819 u106 106),Z1465,Z1465⟩,⟨Z2369,Z5708,Z2369,Z2369⟩,⟨(R u127 Z3152 127),(R Z6752 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4340,Z7656,(R Z697 u30 30)⟩,⟨Z1757,Z5117,Z1757,Z1757⟩,⟨(R u49 Z2550 49),Z5783,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3294 127),(R Z6900 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,(R (R Z7100 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R (R u20 Z991 20) u24 24),Z4524,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5486,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2846 127),(R (R Z6096 u70 70) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3774,(R Z7232 u82 82),(R u15 Z308 15)⟩,⟨(R u94 Z1320 94),(R Z4661 u106 106),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5582,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3023 63),Z6568,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4016,Z7392,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z4855,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R Z2399 u106 106),Z5724,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R Z3202 u30 30),Z6776,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z741 15),Z4370,Z7686,(R u15 Z741 15)⟩,⟨Z1798,Z5147,Z1798,Z1798⟩,⟨(R u113 Z2635 113),Z5810,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3335,(R (R (R Z6925 u40 40) u70 70) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,Z7136,(R u65 Z70 65)⟩,⟨Z1174,Z4544,Z1174,Z1174⟩,⟨Z2083,(R Z5514 u106 106),Z2083,Z2083⟩,⟨(R u88 Z2903 88),(R Z6188 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z375 u40 40),Z3848,(R (R Z7263 u82 82) u118 118),(R Z375 u40 40)⟩,⟨Z1381,Z4703,Z1381,Z1381⟩,⟨Z2329,Z5615,Z2329,Z2329⟩,⟨Z3086,(R (R Z6650 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4140,(R (R (R Z7471 u40 40) u85 85) u104 104),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4883 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2479 u40 40) u44 44),Z5742,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3241 63),Z6825,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4408,(R (R (R Z7752 u40 40) u104 104) u118 118),(R u15 Z760 15)⟩,⟨(R Z1841 u40 40),Z5164,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2679,(R Z5839 u106 106),Z2679,Z2679⟩,⟨Z3420,(R Z6998 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3701,(R (R Z7173 u82 82) u85 85),(R u65 Z129 65)⟩,⟨Z1248,Z4580,Z1248,Z1248⟩,⟨(R Z2134 u106 106),Z5540,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2956 113),(R (R Z6268 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3878,(R (R Z7290 u82 82) u118 118),(R u65 Z441 65)⟩,⟨(R u20 Z1409 20),Z4759,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2353,Z5658,Z2353,Z2353⟩,⟨(R u108 Z3111 108),Z6732,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4178,(R (R Z7614 u40 40) u104 104),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5092,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2532 113),Z5758,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4440,(R (R Z7781 u40 40) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1885,Z5192,Z1885,Z1885⟩,⟨(R u49 Z2712 49),Z5865,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3512,(R Z7033 u70 70),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,Z7062,(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z4498,(R (R (R Z7832 u40 40) u104 104) u118 118),(R Z967 u84 84)⟩,⟨Z1934,Z5462,Z1934,Z1934⟩,⟨(R u63 Z2811 63),Z6028,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z249,Z3758,(R (R Z7201 u82 82) u85 85),Z249⟩,⟨Z1302,Z4636,Z1302,Z1302⟩,⟨(R Z2214 u44 44),(R Z5566 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2995,Z6472,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z486 76),Z3994,(R Z7341 u118 118),(R u76 Z486 76)⟩,⟨(R u94 Z1479 94),Z4823,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2377,Z5712,Z2377,Z2377⟩,⟨(R u127 Z3163 127),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4344 u106 106),Z7666,(R u94 Z709 94)⟩,⟨(R Z1762 u106 106),Z5127,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2575 113),Z5787,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3298 127),(R (R Z6905 u70 70) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,Z7106,(R u1 Z36 1)⟩,⟨Z1037,Z4529,Z1037,Z1037⟩,⟨Z1993,(R Z5490 u106 106),Z1993,Z1993⟩,⟨(R u127 Z2852 127),Z6120,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3816,(R Z7237 u82 82),(R u79 Z331 79)⟩,⟨(R u94 Z1327 94),(R Z4666 u106 106),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5586,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u63 Z3037 63),(R (R Z6604 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4028,(R Z7397 u118 118),(R u79 Z555 79)⟩,⟨(R u94 Z1539 94),Z4859,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5728,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3213 94),(R (R (R Z6786 u40 40) u85 85) u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z745 79),Z4377,Z7735,(R u79 Z745 79)⟩,⟨Z1810,Z5152,Z1810,Z1810⟩,⟨Z2652,Z5814,Z2652,Z2652⟩,⟨Z3375,(R (R (R Z6964 u40 40) u70 70) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R (R Z7145 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4548,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2089,Z5523,Z2089,Z2089⟩,⟨(R u49 Z2921 49),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3859,(R (R Z7270 u82 82) u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨Z1390,Z4714,Z1390,Z1390⟩,⟨Z2339,Z5623,Z2339,Z2339⟩,⟨(R Z3095 u44 44),(R Z6712 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4147,(R Z7487 u85 85),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4887 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2510 49),Z5746,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),(R (R Z6841 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4417,Z7758,(R u15 Z767 15)⟩,⟨Z1847,(R Z5174 u106 106),Z1847,Z1847⟩,⟨Z2687,(R Z5843 u106 106),Z2687,Z2687⟩,⟨Z3455,(R (R (R Z7009 u40 40) u70 70) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3708,(R Z7179 u82 82),(R u20 Z153 20)⟩,⟨Z1264,Z4592,Z1264,Z1264⟩,⟨Z2143,Z5546,Z2143,Z2143⟩,⟨Z2968,(R Z6304 u85 85),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z450 65),Z3882,(R Z7295 u85 85),(R u65 Z450 65)⟩,⟨(R u76 Z1423 76),Z4765,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2357,Z5668,Z2357,Z2357⟩,⟨Z3115,Z6738,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z659 79),Z4188,Z7622,(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5100,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z5765,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3266 63),Z6878,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4450,(R (R Z7800 u40 40) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1896,Z5422,Z1896,Z1896⟩,⟨(R u49 Z2719 49),Z5870,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3521,(R Z7037 u82 82),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,Z7067,(R u65 Z23 65)⟩,⟨(R u20 Z974 20),Z4513,(R Z7849 u118 118),(R u20 Z974 20)⟩,⟨Z1944,Z5469,Z1944,Z1944⟩,⟨(R u63 Z2821 63),(R Z6054 u70 70),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3762,(R (R (R Z7220 u40 40) u82 82) u104 104),(R Z268 u22 22)⟩,⟨(R Z1309 u30 30),Z4646,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u108 Z2223 108),(R Z5570 u106 106),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3012 u106 106),Z6490,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 Z499 76),Z4000,Z7356,(R u76 Z499 76)⟩,⟨(R Z1499 u85 85),Z4838,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2384,Z5716,Z2384,Z2384⟩,⟨Z3175,(R (R Z6762 u82 82) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z726 15),Z4352,(R (R (R Z7671 u40 40) u104 104) u118 118),(R u15 Z726 15)⟩,⟨Z1782,Z5139,Z1782,Z1782⟩,⟨(R u49 Z2610 49),(R Z5796 u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3318,(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,Z7114,(R u1 Z40 1)⟩,⟨(R Z1048 u22 22),Z4536,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2015,Z5498,Z2015,Z2015⟩,⟨Z2870,(R (R Z6143 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z341 79),Z3827,(R Z7251 u82 82),(R u79 Z341 79)⟩,⟨Z1343,Z4676,Z1343,Z1343⟩,⟨Z2312,(R Z5601 u106 106),Z2312,Z2312⟩,⟨(R u127 Z3051 127),(R (R Z6639 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4038,(R (R (R Z7427 u40 40) u85 85) u104 104),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z4865,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5733 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3222 94),Z6809,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z749 79),Z4388,(R (R Z7741 u40 40) u104 104),(R u79 Z749 79)⟩,⟨Z1815,Z5156,Z1815,Z1815⟩,⟨(R u20 Z2660 20),(R Z5820 u106 106),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3392,(R (R (R Z6975 u40 40) u70 70) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,(R (R (R Z7156 u40 40) u104 104) u118 118),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4552,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2105,Z5532,Z2105,Z2105⟩,⟨(R u49 Z2932 49),(R Z6220 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3863,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R u1 Z408 1)⟩,⟨Z1395,Z4722,Z1395,Z1395⟩,⟨Z2344,(R Z5637 u106 106),Z2344,Z2344⟩,⟨(R u108 Z3100 108),(R Z6719 u70 70),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z619 15),Z4158,Z7575,(R u15 Z619 15)⟩,⟨(R Z1629 u30 30),Z4899,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2524 49),Z5750,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),(R Z6846 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4422,(R Z7766 u118 118),(R u79 Z788 79)⟩,⟨Z1854,Z5179,Z1854,Z1854⟩,⟨(R Z2696 u84 84),(R Z5847 u106 106),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3465,(R (R (R Z7016 u40 40) u70 70) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3719,(R Z7185 u82 82),(R u76 Z176 76)⟩,⟨Z1282,Z4604,Z1282,Z1282⟩,⟨Z2153,Z5550,Z2153,Z2153⟩,⟨Z2977,Z6404,Z2977,Z2977⟩⟩,⟨⟨Z465,Z3915,Z7320,Z465⟩,⟨(R u76 Z1430 76),(R Z4806 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2361,(R Z5673 u106 106),Z2361,Z2361⟩,⟨Z3124,Z6742,Z3124,Z3124⟩⟩,⟨⟨Z676,Z4316,Z7644,Z676⟩,⟨Z1723,Z5105,Z1723,Z1723⟩,⟨(R u49 Z2542 49),(R Z5771 u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),Z6882,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z917,Z4458,Z7807,Z917⟩,⟨Z1911,Z5429,Z1911,Z1911⟩,⟨Z2756,(R Z5962 u82 82),Z2756,Z2756⟩,⟨Z3536,(R Z7044 u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7081 u85 85),(R u65 Z27 65)⟩,⟨(R u20 Z984 20),Z4518,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5477,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2834 127),(R (R (R Z6075 u40 40) u70 70) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z273 u22 22),Z3767,(R Z7228 u82 82),(R Z273 u22 22)⟩,⟨(R Z1314 u30 30),(R Z4657 u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u108 Z2273 108),Z5577,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3016 u106 106),(R (R Z6543 u40 40) u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z529 15),Z4007,(R (R Z7380 u40 40) u104 104),(R u15 Z529 15)⟩,⟨(R u94 Z1530 94),Z4851,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2394,Z5720,Z2394,Z2394⟩,⟨Z3198,Z6767,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z731 15),Z4360,Z7677,(R u15 Z731 15)⟩,⟨Z1789,Z5143,Z1789,Z1789⟩,⟨(R u113 Z2624 113),(R Z5800 u106 106),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3324,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R (R Z7130 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R Z1154 u24 24),Z4540,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2025 u104 104),Z5508,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6172 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z349,Z3831,(R Z7256 u82 82),Z349⟩,⟨Z1369,Z4690,Z1369,Z1369⟩,⟨Z2319,Z5608,Z2319,Z2319⟩,⟨(R u127 Z3062 127),(R (R (R Z6646 u40 40) u104 104) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4132,(R Z7450 u85 85),(R u76 Z602 76)⟩,⟨(R u94 Z1549 94),Z4872,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5737 u106 106),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3234 63),Z6819,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4400,Z7747,(R u79 Z753 79)⟩,⟨Z1822,Z5160,Z1822,Z1822⟩,⟨(R u20 Z2665 20),Z5835,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3399,(R Z6993 u70 70),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,Z7162,(R u65 Z118 65)⟩,⟨Z1235,(R Z4564 u106 106),Z1235,Z1235⟩,⟨Z2128,Z5536,Z2128,Z2128⟩,⟨(R u113 Z2947 113),(R Z6232 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3873,(R Z7282 u82 82),(R u1 Z426 1)⟩,⟨Z1401,Z4730,Z1401,Z1401⟩,⟨Z2349,Z5653,Z2349,Z2349⟩,⟨(R u108 Z3107 108),(R Z6728 u70 70),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4168,Z7596,(R u15 Z634 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z4903,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2528 113),(R Z5754 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),(R Z6861 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4432,(R (R Z7776 u40 40) u104 104),(R u79 Z793 79)⟩,⟨(R u108 Z1864 108),Z5186,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2700,(R Z5851 u106 106),Z2700,Z2700⟩,⟨Z3493,(R (R (R Z7021 u40 40) u70 70) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3737,(R (R Z7190 u82 82) u85 85),(R Z190 u84 84)⟩,⟨Z1287,Z4612,Z1287,Z1287⟩,⟨(R Z2159 u44 44),Z5554,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2984,Z6428,Z2984,Z2984⟩⟩,⟨⟨Z478,(R Z3947 u106 106),(R Z7330 u118 118),Z478⟩,⟨(R u76 Z1439 76),Z4814,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2365,(R Z5692 u106 106),Z2365,Z2365⟩,⟨(R u63 Z3137 63),Z6747,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z693,Z4326,Z7649,Z693⟩,⟨Z1737,Z5112,Z1737,Z1737⟩,⟨(R u49 Z2546 49),Z5777,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),(R Z6891 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u20 Z925 20),Z4468,(R (R Z7820 u40 40) u104 104),(R u20 Z925 20)⟩,⟨Z1922,(R Z5447 u106 106),Z1922,Z1922⟩,⟨Z2767,Z5982,Z2767,Z2767⟩,⟨Z3559,(R Z7049 u82 82),Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35454 ok35454)
