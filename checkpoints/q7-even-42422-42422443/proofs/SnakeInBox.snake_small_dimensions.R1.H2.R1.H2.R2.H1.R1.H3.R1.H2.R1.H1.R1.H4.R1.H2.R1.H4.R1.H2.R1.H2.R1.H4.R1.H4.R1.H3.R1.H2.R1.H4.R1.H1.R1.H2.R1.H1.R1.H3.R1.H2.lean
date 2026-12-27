import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s30147 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375425) (lf 155653) (lf 155653)) (node (lf 270351) (lf 837755296490553372) (lf 270351) (lf 270351)) (node (lf 106115557187765) (lf 122606553071652) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876131) (lf 765702102512386084) (lf 1876131) (lf 1876131))) (node (node (lf 2885787659) (lf 3187075) (lf 2885787659) (lf 2885787659)) (node (lf 127005875364007) (lf 131953610063926) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047094343) (lf 990896933999181884) (lf 7047094343) (lf 7047094343)) (node (lf 16040943823) (lf 846770194340085802) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940489) (lf 878307492667850806) (lf 9731940489) (lf 9731940489)) (node (lf 33538661834789) (lf 1080977167783411756) (lf 33538661834789) (lf 33538661834789)) (node (lf 12322920481182758518798) (lf 8117197971152999383048) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 66528306077785) (lf 891816085681651772) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84628054252200188107210772) (lf 9150548910053085855760) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524279136281) (lf 1004410478170505224) (lf 66524279136281) (lf 66524279136281)) (node (lf 729175) (lf 6936804511016068513804) (lf 729175) (lf 729175)) (lf 17248952513))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564823) (lf 9150422815860589019164) (lf 1564823) (lf 1564823)) (node (lf 1564859) (lf 105014501179430) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 828752497295687716) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957921293) (lf 878307490117713936) (lf 24740957921293) (lf 24740957921293)) (node (lf 1053937981793255562) (lf 131955086458956) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12101460473105837752328) (lf 1098986074036666436) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 7852679251) (lf 8117396152626348228658) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 107215269625920) (lf 14161436819) (lf 14161436819)) (node (lf 103916265447603) (lf 8855355988668131672116) (lf 103916265447603) (lf 103916265447603)) (node (lf 7583965261) (lf 7231889363602151653384) (lf 7583965261) (lf 7583965261)) (node (lf 140754200461496) (lf 990895279094595644) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 828750302635262088) (lf 112160387203096) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 136901614280857) (lf 860278797688422412) (lf 136901614280857) (lf 136901614280857)) (node (lf 121510733439131) (lf 891789697939456012) (lf 121510733439131) (lf 121510733439131)) (lf 3490065))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (node (lf 10805813401) (lf 1116978477817331740) (lf 10805813401) (lf 10805813401)) (node (lf 565315) (lf 1004411579963850794) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 891802891542118436) (lf 15503777959) (lf 15503777959))) (node (node (lf 7526974222789667537028) (lf 981874339434151964) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384971407) (lf 837765192095219756) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410282221707) (lf 1098989372571549770) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727597867109) (lf 990889781536456754) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 99516339658901) (lf 702640715028725776) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996881045) (lf 9150503900445091135552) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569875) (lf 882780299124572168) (lf 14698569875) (lf 14698569875)) (node (lf 14020102025498824769596) (lf 107759119564868) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1286173) (lf 8043591147639215128600) (lf 1286173) (lf 1286173)) (node (lf 138001394393259) (lf 1004393986301149204) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605901) (lf 801722102901522452) (lf 68725718605901) (lf 68725718605901)) (lf 3522845))) (node (node (node (lf 13355901063) (lf 3441009) (lf 13355901063) (lf 13355901063)) (node (lf 10773348923200854310916) (lf 105564793733166) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5839118407) (lf 1004406083345154104) (lf 5839118407) (lf 5839118407)) (node (lf 16175161549) (lf 9003001990056021557284) (lf 16175161549) (lf 16175161549))) (node (node (lf 13892706443) (lf 16107462768) (lf 13892706443) (lf 13892706443)) (node (lf 92487031319405306755432466) (lf 927843783054671916) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132458639373) (lf 12818645080) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121147479) (lf 945857082321141816) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282175639) (lf 1080943082922672144) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669491) (lf 8855419053356566134862) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269451923604) (lf 6789140486433576091660) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023647) (lf 6980042832) (lf 2023647) (lf 2023647))) (node (node (lf 88521223348365) (lf 963853891463200792) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064504365) (lf 105013293416468) (lf 33539064504365) (lf 33539064504365)) (node (lf 1585337443753328720) (lf 846758100785922068) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 3359023)))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (node (lf 516119) (lf 1080949679992438812) (lf 516119) (lf 516119)) (node (lf 864795044787683484) (lf 1098983323445657636) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1892515) (lf 6936777502612443775012) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 1035927981061849222) (lf 119859250413626) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047012361) (lf 909834889686761540) (lf 7047012361) (lf 7047012361)) (node (lf 16040714415) (lf 882798990822244394) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 981886984287633466) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 1117012562409111596) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071978770998050958) (lf 666607517547266056) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 113643749955258445950943320) (lf 909830484191166524) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84122774184073) (lf 85772107743256) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524816023577) (lf 122604673957896) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973401625) (lf 8117396131735627300876) (lf 5973401625) (lf 5973401625)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 3440975) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140627507527822) (lf 9150449837458353291292) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11806208975238779568160) (lf 122606687289382) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876133) (lf 7231970443788607258660) (lf 1876133) (lf 1876133))) (node (node (lf 80999653353768227677749252) (lf 107212584615960) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 136353267253326) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033081294923) (lf 122608834707526) (lf 50033081294923) (lf 50033081294923)) (node (lf 7718199347) (lf 846774592386596914) (lf 7718199347) (lf 7718199347))) (node (node (lf 29139004497941) (lf 1117012567442522202) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996995749) (lf 7084387493895012302902) (lf 103915996995749) (lf 103915996995749)) (node (lf 925777) (lf 6936804508817045258248) (lf 925777) (lf 925777)) (node (lf 8255135803) (lf 891820484265033796) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107127819) (lf 131951596797976) (lf 6107127819) (lf 6107127819)) (node (lf 1116994424628740248) (lf 882810539720867852) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 120410684874907) (lf 990868890010124300) (lf 120410684874907) (lf 120410684874907)) (lf 3227925))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (node (lf 12953329817) (lf 12482723884) (lf 12953329817) (lf 12953329817)) (node (lf 1614019) (lf 105014769811498) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044900) (lf 909817290051633188) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 918820095555379332) (lf 11678277678) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174669969) (lf 864790088797028396) (lf 16174669969) (lf 16174669969)) (node (lf 8634004080183119200394) (lf 14965997648) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13724936103172250681396) (lf 8117414170323392626744) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12147957909) (lf 105562780467216) (lf 12147957909) (lf 12147957909)) (node (lf 6936804533563976614036) (lf 9150548936441364922432) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832787605) (lf 891787498916200456) (lf 14832787605) (lf 14832787605)) (node (lf 974959) (lf 108857557385286) (lf 974959) (lf 974959))) (node (node (lf 51131384569869) (lf 7896071238244798824472) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001260109979) (lf 1004406080929234964) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241755165) (lf 6936804515414115024916) (lf 6241755165) (lf 6241755165)) (lf 3522847))) (node (node (node (lf 13745036271621) (lf 3539313) (lf 13745036271621) (lf 13745036271621)) (node (lf 125356406513826) (lf 102266661453876) (lf 125356406513826) (lf 125356406513826)) (node (lf 118211393151111) (lf 105015709139000) (lf 118211393151111) (lf 118211393151111)) (node (lf 131957100675276) (lf 891803991053746214) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 1187857) (lf 98960543219756) (lf 1187857) (lf 1187857)) (node (lf 102816619585683) (lf 918839882200645676) (lf 102816619585683) (lf 102816619585683)) (node (lf 13758980293) (lf 120959097700444) (lf 13758980293) (lf 13758980293)) (node (lf 16712130803) (lf 1098979471933440056) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 8855247882485865283600) (lf 12282159239) (lf 12282159239)) (node (lf 135801968418967) (lf 9150566962934502342742) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254355) (lf 8117306059743079727116) (lf 65426915254355) (lf 65426915254355)) (node (lf 8658067577) (lf 134148204068944) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386137229) (lf 10469343260) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860077) (lf 860280998322323492) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585337443484827680) (lf 9002893894868871446548) (lf 1585337443484827680) (lf 1585337443484827680)) (lf 3195187)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 1319055) (lf 6862999529118679597084) (lf 1319055) (lf 1319055)) (node (lf 103916332548252) (lf 860288695038050342) (lf 103916332548252) (lf 103916332548252)) (node (lf 1990851) (lf 801730899531415588) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 58827831894059) (lf 112163071557696) (lf 58827831894059) (lf 58827831894059)) (node (lf 7047159877) (lf 945863686705791044) (lf 7047159877) (lf 7047159877)) (node (lf 1657386792662138960) (lf 93464394596394) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10134659219) (lf 927848738507571264) (lf 10134659219) (lf 10134659219)) (node (lf 64325524332597) (lf 8043600166933097791534) (lf 64325524332597) (lf 64325524332597)) (node (lf 44535523155985) (lf 6936714436824497684488) (lf 44535523155985) (lf 44535523155985)) (node (lf 113643749955257345633878072) (lf 103359999246396) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 101715631349909) (lf 9150287705672744402968) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288719541) (lf 122604674023432) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120901657) (lf 846753701128798220) (lf 8120901657) (lf 8120901657)) (lf 3293449))) (node (node (node (lf 4630618117) (lf 3227987) (lf 4630618117) (lf 4630618117)) (node (lf 4362346525) (lf 7896134290838605381660) (lf 4362346525) (lf 4362346525)) (node (lf 11806492703664705568800) (lf 1098983323579875366) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 8117414159328276348964) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720907) (lf 1116982327987077144) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 131956025983066) (lf 1433647) (lf 1433647)) (node (lf 58829979607051) (lf 108864469794886) (lf 58829979607051) (lf 58829979607051)) (node (lf 16443662515) (lf 882803388868755506) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182836931263069331460) (lf 8855121781696298680336) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 134702322573477) (lf 9150566945342316298294) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 828737105206640648) (lf 1728595) (lf 1728595)) (node (lf 16846250171) (lf 909834883848290372) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 837753097467297816) (lf 12550643867) (lf 12550643867)) (node (lf 33539064487979) (lf 105012756414476) (lf 33539064487979) (lf 33539064487979)) (node (lf 8191345281055680184474) (lf 6567779561946705330196) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3375385))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 352291) (lf 14362001452) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 1004411580500721714) (lf 1613893) (lf 1613893)) (node (lf 2056427) (lf 990882084149657636) (lf 2056427) (lf 2056427))) (node (node (lf 3154255887) (lf 12215148598) (lf 3154255887) (lf 3154255887)) (node (lf 16107552912) (lf 1080962874132037676) (lf 16107552912) (lf 16107552912)) (node (lf 44535388921925) (lf 115461539430482) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712114419) (lf 882806687403638840) (lf 16712114419) (lf 16712114419))) (node (node (lf 6641530511650192507012) (lf 131951059927056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424645268) (lf 1116998269026631744) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443482309) (lf 990866690986868744) (lf 16443482309) (lf 16443482309)) (node (lf 2105583) (lf 990900775847395398) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663780156267462668) (lf 7896134288639582126104) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150620029082) (lf 1004413777510744084) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 8117396136133673811988) (lf 14832853149) (lf 14832853149)) (lf 3260709))) (node (node (node (lf 84122371432581) (lf 3342709) (lf 84122371432581) (lf 84122371432581)) (node (lf 1368103) (lf 117659824472116) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 1098983324787834936) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 801734197529428010) (lf 1957999) (lf 1957999))) (node (node (lf 10035389073414974177288) (lf 105557613084716) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8929043885775664726162) (lf 1116998268757737516) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13758980237) (lf 5460866824533992112136) (lf 13758980237) (lf 13758980237)) (node (lf 16577880279) (lf 1098979471933505592) (lf 16577880279) (lf 16577880279))) (node (node (lf 1253401) (lf 864770301614358544) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 1117012562677792858) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 6567806579146423091212) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658034801) (lf 1098999263142838360) (lf 8658034801) (lf 8658034801))) (node (node (lf 6936696433977169445004) (lf 105563585773596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723839311925) (lf 1004410480049553444) (lf 68723839311925) (lf 68723839311925)) (node (lf 876647) (lf 990873288056700948) (lf 876647) (lf 876647)) (lf 3424567)))) (node (node (node (node (lf 1335435) (lf 3457353) (lf 1335435) (lf 1335435)) (node (lf 1269903) (lf 9150404801462079504412) (lf 1269903) (lf 1269903)) (node (lf 516155) (lf 882810541465698342) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 6936804524210208047140) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 10939924496) (lf 13624500363) (lf 13624500363)) (node (lf 129205167055019) (lf 136352327729216) (lf 129205167055019) (lf 129205167055019)) (node (lf 5973352457) (lf 990899682979577924) (lf 5973352457) (lf 5973352457)) (node (lf 1974511) (lf 93465468403754) (lf 1974511) (lf 1974511))) (node (node (lf 12013723795) (lf 1080969474624847936) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 7084387492795500675124) (lf 33538661720085) (lf 33538661720085)) (node (lf 7583965263) (lf 738665111585325064) (lf 7583965263) (lf 7583965263)) (node (lf 1153058410315284664) (lf 945859281747066940) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 720660063086346376) (lf 98966247473176) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 136902151184567) (lf 1098983321566609416) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765696388745191374874) (lf 7305793435686459179020) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3293453))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 270361) (lf 8855419025868775440412) (lf 270361) (lf 270361)) (node (lf 12953526433) (lf 860290894329774122) (lf 12953526433) (lf 12953526433)) (node (lf 16040911047) (lf 882795692287361060) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787525) (lf 864780749122306076) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745452175) (lf 16107143280) (lf 11745452175) (lf 11745452175)) (node (lf 120410416455883) (lf 111063492919370) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846315699) (lf 1098976173398556722) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516339626131) (lf 6641530507245635469328) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702859493557) (lf 864793391358541882) (lf 134702859493557) (lf 134702859493557)) (node (lf 14698602707) (lf 846751502642413576) (lf 14698602707) (lf 14698602707)) (node (lf 14020102025499227619420) (lf 107759119499332) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12550627467) (lf 1116976278525018136) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648939) (lf 1098983321835044876) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810525) (lf 738671708655091732) (lf 1810525) (lf 1810525)) (lf 3375389))) (node (node (node (lf 13355786375) (lf 3211625) (lf 13355786375) (lf 13355786375)) (node (lf 1400995) (lf 1015852) (lf 1400995) (lf 1400995)) (node (lf 13758931077) (lf 1004423675128807474) (lf 13758931077) (lf 13758931077)) (node (lf 16040943787) (lf 990882084149723172) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 14362632278) (lf 9731956871) (lf 9731956871)) (node (lf 32439284441139) (lf 1116992771199516716) (lf 32439284441139) (lf 32439284441139)) (node (lf 42336231399437) (lf 1098993770618060882) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905641205941) (lf 891813887195267128) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838659591) (lf 864770297587662864) (lf 5838659591) (lf 5838659591)) (node (lf 93696104730989123407855638) (lf 9150566957436944203852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134155184259268) (lf 6789068428839538032652) (lf 134155184259268) (lf 134155184259268)) (node (lf 2056431) (lf 111057654382666) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230805) (lf 927825094444171288) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026805) (lf 105013293285396) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827035) (lf 7305757411287486660628) (lf 1827035) (lf 1827035)) (lf 3211559))) (node (node (node (lf 83572078723204) (lf 3449251) (lf 83572078723204) (lf 83572078723204)) (node (lf 10847144912193109418018) (lf 12080611380) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5973270597) (lf 1004411581171810364) (lf 5973270597) (lf 5973270597)) (node (lf 16175194347) (lf 828755795830571050) (lf 16175194347) (lf 16175194347))) (node (node (lf 79724190736521) (lf 136352529055788) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538930286643) (lf 1080976068271767596) (lf 33538930286643) (lf 33538930286643)) (node (lf 990904631520952460) (lf 7231754255613330292744) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577650871) (lf 882808886426894396) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945329673) (lf 7896134284241535614992) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772813337) (lf 860277697908342792) (lf 31339772813337) (lf 31339772813337)) (node (lf 999917328870719638) (lf 765688908372852748) (lf 999917328870719638) (lf 999917328870719638)) (lf 8657969217)) (node (node (lf 8117414155484147122316) (lf 136349911810076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 33538661785629) (lf 122606553006116) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892581) (lf 9003001981259928535060) (lf 1892581) (lf 1892581)) (lf 3391803))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 221207) (lf 864776894657429532) (lf 221207) (lf 221207)) (node (lf 106115557187741) (lf 990896932388569124) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925351) (lf 8117333094534983532580) (lf 1925351) (lf 1925351))) (node (node (lf 5033271307) (lf 3219847) (lf 5033271307) (lf 5033271307)) (node (lf 819750800901554310) (lf 136351656640566) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436399625) (lf 1098983325056270396) (lf 5436399625) (lf 5436399625)) (node (lf 16040943791) (lf 8117414162626811232298) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715085) (lf 864793393975787578) (lf 10805715085) (lf 10805715085)) (node (lf 33538661834773) (lf 113258019799084) (lf 33538661834773) (lf 33538661834773)) (node (lf 113813078204559) (lf 630578721601978376) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306077753) (lf 891816086218522684) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054252196339615170568) (lf 9150566924451595370512) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953542169) (lf 891817738707189768) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120901719) (lf 7231952416195958210572) (lf 8120901719) (lf 8120901719)) (lf 141303889133760))) (node (node (node (lf 1089541) (lf 3391821) (lf 1089541) (lf 1089541)) (node (lf 1826967) (lf 837755300919853084) (lf 1826967) (lf 1826967)) (node (lf 1564855) (lf 945860936248999974) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 8117396144929766834212) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143965709) (lf 981891930814890000) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053944578863022218) (lf 136353133035596) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12101532535098593296392) (lf 1099000917779185732) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 7852679219) (lf 828760194950823986) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 1080976071694614604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 8855364995867386429492) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448785) (lf 765686708812726280) (lf 5436448785) (lf 5436448785)) (node (lf 2056315) (lf 9003002003250161090620) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 113259898847256) (lf 1269787) (lf 1269787)) (node (lf 136902151184537) (lf 1004393985764278284) (lf 136902151184537) (lf 136902151184537)) (node (lf 138003542139083) (lf 891789699013197836) (lf 138003542139083) (lf 138003542139083)) (lf 3522833))) (node (node (node (lf 11074117765) (lf 3539291) (lf 11074117765) (lf 11074117765)) (node (lf 10805813393) (lf 11677319212) (lf 10805813393) (lf 10805813393)) (node (lf 581699) (lf 105014769614890) (lf 581699) (lf 581699)) (node (lf 1108016365720617126) (lf 891802892078989348) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 918813498284261508) (lf 1080953531236483100) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959233624260750) (lf 864786790262095916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 129206509461643) (lf 1099000918181838922) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727597867061) (lf 1098976173398753330) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537345173) (lf 9664036880) (lf 10537345173) (lf 10537345173)) (node (lf 134702859460773) (lf 918839885421969472) (lf 134702859460773) (lf 134702859460773)) (node (lf 8929206034056095482002) (lf 882780299661443080) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1056887) (lf 1098986069003272260) (lf 1056887) (lf 1056887))) (node (node (lf 33537050976269) (lf 810731504132325400) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393243) (lf 1004396185324437524) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398229021) (lf 801722103438393364) (lf 51133398229021) (lf 51133398229021)) (lf 3359007))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 10773348927598900822020) (lf 131953073193006) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6912925767) (lf 882810542673657912) (lf 6912925767) (lf 6912925767)) (node (lf 16175112397) (lf 1098968476817358884) (lf 16175112397) (lf 16175112397))) (node (node (lf 11745222791) (lf 16644333688) (lf 11745222791) (lf 11745222791)) (node (lf 102816619602099) (lf 1080966172666970156) (lf 102816619602099) (lf 102816619602099)) (node (lf 12249052440094493458500) (lf 14966128728) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 8121147447) (lf 101160975990840) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429659287) (lf 1116971880478507024) (lf 14429659287) (lf 14429659287)) (node (lf 101717107859607) (lf 9150566958536455831630) (lf 101717107859607) (lf 101717107859607)) (node (lf 134155184144532) (lf 7231862344203410636812) (lf 134155184144532) (lf 134155184144532)) (node (lf 2023615) (lf 134148203937872) (lf 2023615) (lf 2023615))) (node (node (lf 103914654638229) (lf 9150566928849641881624) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064504349) (lf 122605479460884) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585317652275527712) (lf 9002857866071852417044) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3408175)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 10551816850932691550222) (lf 1116978477548273692) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 105565801365684) (lf 860280998456541222) (lf 105565801365684) (lf 105565801365684)) (node (lf 1990891) (lf 7231925407792333471780) (lf 1990891) (lf 1990891))) (node (node (lf 10403029131) (lf 3506557) (lf 10403029131) (lf 10403029131)) (node (lf 8486322024707295297670) (lf 131953878499386) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973352517) (lf 1004413780731969604) (lf 5973352517) (lf 5973352517)) (node (lf 8855513644349823500462) (lf 882798991359115306) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 102265521143866) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412501) (lf 119855089664044) (lf 64324987412501) (lf 64324987412501)) (node (lf 1071978770998018190) (lf 8117233999950018412552) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 113643749955258445950812216) (lf 909830484728037436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 101715094462613) (lf 6715317487938654404632) (lf 101715094462613) (lf 101715094462613)) (node (lf 11511056563710617616408) (lf 945860934235734024) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 66526426882073) (lf 828739304229896204) (lf 66526426882073) (lf 66526426882073)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 3457359) (lf 4630585349) (lf 4630585349)) (node (lf 1318945) (lf 864776898684125212) (lf 1318945) (lf 1318945)) (node (lf 11806492703664705601592) (lf 990896932522786854) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547845) (lf 7305757420083579682852) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000833945388945089052676) (lf 878307490654584856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538124898317) (lf 131955757547606) (lf 33538124898317) (lf 33538124898317)) (node (lf 58829979623499) (lf 1004418178912763974) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577896691) (lf 8117414167024857743410) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182836931263069331474) (lf 83572547584016) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 103915996995733) (lf 837769594571014198) (lf 103915996995733) (lf 103915996995733)) (node (lf 663569) (lf 7231952413996934955016) (lf 663569) (lf 663569)) (node (lf 16846315739) (lf 891820485338775620) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 136349643374616) (lf 6107389979) (lf 6107389979)) (node (lf 1116998273120780440) (lf 1004411577950584844) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 138003407855771) (lf 76972793921548) (lf 138003407855771) (lf 138003407855771)) (lf 3277077))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 12953329809) (lf 12885426220) (lf 12953329809) (lf 12953329809)) (node (lf 1630403) (lf 1004403883919212594) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 9002920925262728740900) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 12080021539) (lf 1171471) (lf 1171471)) (node (lf 16174817425) (lf 918833285130780716) (lf 16174817425) (lf 16174817425)) (node (lf 8634058123378647646346) (lf 12818645072) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13724918087124272316468) (lf 846777891995222072) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 99516339626117) (lf 112159850332176) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 9150566950839874437184) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443400389) (lf 891787499989942280) (lf 16443400389) (lf 16443400389)) (node (lf 14093889000144529899582) (lf 990900775847329862) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 85837127537679366701088780) (lf 864774699660869656) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001260044443) (lf 882810540257738772) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369885) (lf 7305739396888977145876) (lf 8389369885) (lf 8389369885)) (lf 3178789))) (node (node (node (lf 1677860873) (lf 3178869) (lf 1677860873) (lf 1677860873)) (node (lf 125355399856260) (lf 105565196386356) (lf 125355399856260) (lf 125355399856260)) (node (lf 127008023044231) (lf 105015709204536) (lf 127008023044231) (lf 127008023044231)) (node (lf 16108044492) (lf 91265371340838) (lf 16108044492) (lf 16108044492))) (node (node (lf 44531361898505) (lf 107214463729708) (lf 44531361898505) (lf 44531361898505)) (node (lf 133603213631667) (lf 927847081589604396) (lf 133603213631667) (lf 133603213631667)) (node (lf 112713566560397) (lf 122610311299164) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130791) (lf 945857082723811384) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 7084387473004291375120) (lf 14429642887) (lf 14429642887)) (node (lf 7010591510958326464662) (lf 9150666042126304673878) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 738667311682322444) (lf 47834326425623) (lf 47834326425623)) (node (lf 8658067569) (lf 990907372917162066) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572181645) (lf 98966515908636) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860061) (lf 860285396368900132) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 81369766690836) (lf 843877) (lf 843877)) (lf 3309875)))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 1564833) (lf 7084360458003596869660) (lf 1564833) (lf 1564833)) (node (lf 105565801316508) (lf 1004403883113906214) (lf 105565801316508) (lf 105565801316508)) (node (lf 1990819) (lf 8117369123332002562084) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3506559) (lf 13624270987) (lf 13624270987)) (node (lf 90068884478223274941366282) (lf 113262583201856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973254153) (lf 1004418178778546244) (lf 5973254153) (lf 5973254153)) (node (lf 1657395039200723024) (lf 990885382684540970) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10403094675) (lf 963877535526600768) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 9150449847353957941294) (lf 31339638464533) (lf 31339638464533)) (node (lf 663631) (lf 7231862342004387381256) (lf 663631) (lf 663631)) (node (lf 136905775554745) (lf 990895278289190972) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 101715094446217) (lf 702645113075236888) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 1004423672310235144) (lf 101717107974297) (lf 101717107974297)) (node (lf 8120901657) (lf 846753701665669132) (lf 8120901657) (lf 8120901657)) (lf 3178765))) (node (node (node (lf 2483200005) (lf 3277139) (lf 2483200005) (lf 2483200005)) (node (lf 270365) (lf 8043708243428550230044) (lf 270365) (lf 270365)) (node (lf 12953559225) (lf 1099000915765919782) (lf 12953559225) (lf 12953559225)) (node (lf 7449944167) (lf 846766896878944292) (lf 7449944167) (lf 7449944167))) (node (node (lf 112709673787531) (lf 1116999920173121560) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142328850567594852366) (lf 136354072559706) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 99739700883462732043010058) (lf 122608834904134) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577880275) (lf 882803389405626418) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657363) (lf 9150269686876188377104) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322573461) (lf 7527136375461634375738) (lf 134702322573461) (lf 134702322573461)) (node (lf 63228026216531) (lf 7231970428395444469768) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846119099) (lf 945863679390908484) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 864774695634173976) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550665770) (lf 122604942458892) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675162) (lf 6789140490831622602772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424537))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 417827) (lf 14630469676) (lf 417827) (lf 417827)) (node (lf 5167947781) (lf 105015306551346) (lf 5167947781) (lf 5167947781)) (node (lf 1925323) (lf 90166933454884) (lf 1925323) (lf 1925323))) (node (node (lf 5301739535) (lf 12483584058) (lf 5301739535) (lf 5301739535)) (node (lf 131954281660560) (lf 98964368425004) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132727140427) (lf 122609640079442) (lf 51132727140427) (lf 51132727140427)) (node (lf 136905641320629) (lf 882806687940509752) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237015) (lf 136349106503696) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 7896134317226884448332) (lf 1499191) (lf 1499191)) (node (lf 14832672917) (lf 74773770665992) (lf 14832672917) (lf 14832672917)) (node (lf 2105567) (lf 108858631192646) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736230924) (lf 8043708241229526974488) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150619963546) (lf 105013293219860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733389981) (lf 828743702276407316) (lf 121510733389981) (lf 121510733389981)) (lf 3309861))) (node (node (node (lf 684626317392527492) (lf 3252619) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 30239724199943) (lf 119858847760436) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035945575395639430) (lf 1099000916973879352) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211023) (lf 6936804527508742930474) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035389081661512728588) (lf 107215269134380) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8929061900174174208146) (lf 105561438289964) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14832738501) (lf 6051162634893771505672) (lf 14832738501) (lf 14832738501)) (node (lf 16577880247) (lf 990893080071340088) (lf 16577880247) (lf 16577880247))) (node (node (lf 48929945346069) (lf 7600977371862391160848) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 1117024657305698416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 6789167508031340363788) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056889) (lf 134148204068952) (lf 1056889) (lf 1056889))) (node (node (lf 8117288054694580748428) (lf 112160655638556) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738221912093) (lf 1004411579561197604) (lf 35738221912093) (lf 35738221912093)) (node (lf 942183) (lf 81370840498196) (lf 942183) (lf 942183)) (lf 3211577)))) (node (node (node (node (lf 1597579) (lf 3162443) (lf 1597579) (lf 1597579)) (node (lf 1564827) (lf 7084387479601361141788) (lf 1564827) (lf 1564827)) (node (lf 516151) (lf 1004410480183771174) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 7231952429390097743908) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 89619861700624) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129205167022219) (lf 12885917760) (lf 129205167022219) (lf 129205167022219)) (node (lf 7047094281) (lf 1004423676336767044) (lf 7047094281) (lf 7047094281)) (node (lf 2105585) (lf 6936804531906789441586) (lf 2105585) (lf 2105585))) (node (node (lf 14161207443) (lf 1080971125838446656) (lf 14161207443) (lf 14161207443)) (node (lf 64325524299813) (lf 837768495059386420) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465169) (lf 738665112659066888) (lf 5436465169) (lf 5436465169)) (node (lf 1153058410315284664) (lf 990895278289256508) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 828750302635278484) (lf 100065759117336) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 136901614297241) (lf 860268902083624972) (lf 136901614297241) (lf 136901614297241)) (node (lf 12765696388745191309338) (lf 882782498147827724) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3326221))) (node (node (node (lf 10000343173) (lf 3473751) (lf 10000343173) (lf 10000343173)) (node (lf 4362346513) (lf 9150566931048665137180) (lf 4362346513) (lf 4362346513)) (node (lf 17248559289) (lf 882810541734133802) (lf 17248559289) (lf 17248559289)) (node (lf 16040911015) (lf 882795692824231972) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479126669) (lf 878307490923020316) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 16644014200) (lf 16040452267) (lf 16040452267)) (node (lf 129206509478091) (lf 122609103208522) (lf 129206509478091) (lf 129206509478091)) (node (lf 16309182643) (lf 990889780731117618) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312403) (lf 6862891436130552741904) (lf 10537312403) (lf 10537312403)) (node (lf 101716973625493) (lf 918836586887086138) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 8117414143935113560072) (lf 16309215443) (lf 16309215443)) (node (lf 14020102025499227619388) (lf 1098986069003206724) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14698111115) (lf 83571205570584) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648923) (lf 860277698713649172) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869901) (lf 9002749779680795328532) (lf 6241869901) (lf 6241869901)) (lf 3391773))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 1466531) (lf 98967723868206) (lf 1466531) (lf 1466531)) (node (lf 15369543813) (lf 122607492726834) (lf 15369543813) (lf 15369543813)) (node (lf 16846250187) (lf 90166933520420) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745239183) (lf 14362894422) (lf 11745239183) (lf 11745239183)) (node (lf 32439284424723) (lf 100063880069164) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132458688525) (lf 1099000918718709842) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712114357) (lf 891813888269008952) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838921751) (lf 918813493921415184) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 981896877275037772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120960373522580) (lf 666609716033650700) (lf 120960373522580) (lf 120960373522580)) (node (lf 2056415) (lf 111057654448202) (lf 2056415) (lf 2056415))) (node (node (lf 103914386186381) (lf 8043744270026546003992) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026797) (lf 122605479329812) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827031) (lf 846758099175309332) (lf 1827031) (lf 1827031)) (lf 3162411))) (node (node (node (lf 83572548509830) (lf 3473785) (lf 83572548509830) (lf 83572548509830)) (node (lf 10847144907794593103878) (lf 102266795671606) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047012421) (lf 1004418178241675324) (lf 7047012421) (lf 7047012421)) (node (lf 16175194343) (lf 828755796904312874) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956877) (lf 878307492130979886) (lf 9731956877) (lf 9731956877)) (node (lf 31339638579237) (lf 1117004865827602476) (lf 31339638579237) (lf 31339638579237)) (node (lf 1695823) (lf 7305541231908302716936) (lf 1695823) (lf 1695823)) (node (lf 9150697582724241866934) (lf 882808886963765308) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 48932092846101) (lf 8043708236831480463376) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524279136309) (lf 860278797419986952) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108007568553951382) (lf 8117333081340843999244) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1056833)) (node (node (lf 8117414157133615890572) (lf 10469998620) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570810925) (lf 945860936114782244) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925349) (lf 1098959680724336660) (lf 1925349) (lf 1925349)) (lf 3473723))))) (node (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 221199) (lf 918820090991181852) (lf 221199) (lf 221199)) (node (lf 103916399665309) (lf 1004423674189283364) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990887) (lf 765702103586127908) (lf 1990887) (lf 1990887))) (node (node (lf 5033287691) (lf 3375485) (lf 5033287691) (lf 5033287691)) (node (lf 1035927981531652258) (lf 12214829110) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7047159879) (lf 891820491177246788) (lf 7047159879) (lf 7047159879)) (node (lf 16040911055) (lf 846770195413827626) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715081) (lf 878307492936286266) (lf 10805715081) (lf 10805715081)) (node (lf 64325524299827) (lf 1117010363385823276) (lf 64325524299827) (lf 64325524299827)) (node (lf 1071978770998051014) (lf 6936642379230459625480) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528305946681) (lf 8117459208518689669180) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84628054252200188107210760) (lf 981863891926204432) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524816023605) (lf 1004411577682149384) (lf 66524816023605) (lf 66524816023605)) (node (lf 5973401625) (lf 828739302619283468) (lf 5973401625) (lf 5973401625)) (lf 3162371))) (node (node (node (lf 872488965) (lf 3359055) (lf 872488965) (lf 872488965)) (node (lf 1564815) (lf 7527136358968959959068) (lf 1564815) (lf 1564815)) (node (lf 1564847) (lf 1004418176765280294) (lf 1564847) (lf 1564847)) (node (lf 2007269) (lf 828752498369429540) (lf 2007269) (lf 2007269))) (node (node (lf 42334217707533) (lf 10939990040) (lf 42334217707533) (lf 42334217707533)) (node (lf 8633913991695749628042) (lf 13691224140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12101532535098593280008) (lf 1004413780866187334) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 7986896979) (lf 9002839868166017318962) (lf 7986896979) (lf 7986896979))) (node (node (lf 1220629) (lf 981897981551394894) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 963869284625989684) (lf 101716973740181) (lf 101716973740181)) (node (lf 7583965261) (lf 765686709349597192) (lf 7583965261) (lf 7583965261)) (node (lf 8389615707) (lf 1098981670956892220) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 117657945423896) (lf 3959660571) (lf 3959660571)) (node (lf 864792845495992472) (lf 860288693293219852) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 138003542139035) (lf 909804097522712588) (lf 138003542139035) (lf 138003542139035)) (lf 3178773))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 12953329821) (lf 12080021548) (lf 12953329821) (lf 12953329821)) (node (lf 614467) (lf 105014769680426) (lf 614467) (lf 614467)) (node (lf 8121032805) (lf 891802893152731172) (lf 8121032805) (lf 8121032805))) (node (node (lf 918820095555379338) (lf 1335340) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12953444497) (lf 819754091852234796) (lf 12953444497) (lf 12953444497)) (node (lf 8634058124478226456770) (lf 115461539381328) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13724936103172250681444) (lf 846777890384609336) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 99516071190661) (lf 98965710602256) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460757) (lf 8855365002464456196160) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832787653) (lf 882780300735184904) (lf 14832787653) (lf 14832787653)) (node (lf 1056879) (lf 1098986069003403332) (lf 1056879) (lf 1056879))) (node (node (lf 51129237020685) (lf 7084387477402337886232) (lf 51129237020685) (lf 51129237020685)) (node (lf 102816351084699) (lf 1004400583371014164) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605853) (lf 801722104512135188) (lf 68725718605853) (lf 68725718605853)) (lf 3408159))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88255274414894044026257412) (lf 136351119769646) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5839052807) (lf 1004410481391730744) (lf 5839052807) (lf 5839052807)) (node (lf 131957100675276) (lf 846767994779959334) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 13892706439) (lf 1335420) (lf 13892706439) (lf 13892706439)) (node (lf 133602945179827) (lf 1116994970222805036) (lf 133602945179827) (lf 133602945179827)) (node (lf 12249052440094493458444) (lf 134153237332056) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7986798647) (lf 990893079265935416) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 7527082309176361648144) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 9150666037728258162766) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 738667310071709708) (lf 1761367) (lf 1761367)) (node (lf 1958079) (lf 120953259130960) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682645) (lf 981868289972715544) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860085) (lf 860278799299035172) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585337443753328672) (lf 882786896194338836) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3457327)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 1319067) (lf 85770228826140) (lf 1319067) (lf 1319067)) (node (lf 864795044787683484) (lf 860285396503117862) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1925315) (lf 7453286336677250744356) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 136351925076026) (lf 1400875) (lf 1400875)) (node (lf 7047094341) (lf 107764957970500) (lf 7047094341) (lf 7047094341)) (node (lf 1974385) (lf 882798992432857130) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 918841539252813888) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286629) (lf 136347764326444) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781650092016033906830) (lf 9002677715489687502856) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 113643491687329514818043960) (lf 8117477222917199183932) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 101715094462601) (lf 7084252369413516525592) (lf 101715094462601) (lf 101715094462601)) (node (lf 11511308769138242404404) (lf 1004418174752014344) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 991321) (lf 9002839847275296391180) (lf 991321) (lf 991321)) (lf 3293443))) (node (node (node (lf 1409392645) (lf 3490127) (lf 1409392645) (lf 1409392645)) (node (lf 2214830105) (lf 8043699236229295472668) (lf 2214830105) (lf 2214830105)) (node (lf 96718788228421268288241696) (lf 1004423674323501094) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547813) (lf 846766895268331556) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017446539126980612) (lf 963859940656201752) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538124849165) (lf 136353804124246) (lf 33538124849165) (lf 33538124849165)) (node (lf 50032947060747) (lf 122608834773062) (lf 50032947060747) (lf 50032947060747)) (node (lf 16846332147) (lf 846774593460338738) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182836929063844724740) (lf 7526956208386795044880) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702859460787) (lf 864791192335286326) (lf 134702859460787) (lf 134702859460787)) (node (lf 7583965201) (lf 828737103596027912) (lf 7583965201) (lf 7583965201)) (node (lf 16846315707) (lf 909834882237677636) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 10201563160) (lf 10537361555) (lf 10537361555)) (node (lf 1116998273120764056) (lf 105012756348940) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 138003407790235) (lf 990868890010189836) (lf 138003407790235) (lf 138003407790235)) (lf 3293461))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 303139) (lf 13690830892) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 882810542271004722) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 945846087204864036) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973579) (lf 12080930868) (lf 1140973579) (lf 1140973579)) (node (lf 12886327440) (lf 927840484519739436) (lf 12886327440) (lf 12886327440)) (node (lf 8634058124478159274122) (lf 14966128720) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936101522781798452) (lf 9002857885863061717048) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10537312389) (lf 113259361976336) (lf 10537312389) (lf 10537312389)) (node (lf 9002839869819446395028) (lf 9150666030031676768320) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14161584277) (lf 909801897425715208) (lf 14161584277) (lf 14161584277)) (node (lf 2105595) (lf 108858631127110) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280084) (lf 9150503878454858579992) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 1004410478975811604) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718491165) (lf 828743700665794580) (lf 68725718491165) (lf 68725718491165)) (lf 3195173))) (node (node (node (lf 9739988966106397196292) (lf 3277173) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1026919682161262724) (lf 112162266251316) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035945575865442498) (lf 122607895248952) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15705342156) (lf 6789203553321033809962) (lf 15705342156) (lf 15705342156))) (node (node (lf 44531361882121) (lf 102259078152236) (lf 44531361882121) (lf 44531361882121)) (node (lf 6863008549520194945170) (lf 963875879145439276) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832738507) (lf 134153237332072) (lf 14832738507) (lf 14832738507)) (node (lf 16712130775) (lf 990893079266000952) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 837748703850086416) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 1117010363654537302) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419557713788950) (lf 9002749775282748817420) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1056893) (lf 115455700959314) (lf 1056893) (lf 1056893))) (node (node (lf 121508719730837) (lf 100066027552796) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738221977645) (lf 860290893927120932) (lf 35738221977645) (lf 35738221977645)) (node (lf 876645) (lf 990873288056635412) (lf 876645) (lf 876645)) (lf 3326259)))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 1826977) (lf 8043591149838238384156) (lf 1826977) (lf 1826977)) (node (lf 1564735) (lf 860290894061338662) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 801730900605157412) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476885643) (lf 734172510832263184) (lf 11476885643) (lf 11476885643)) (node (lf 90068884532266470469812234) (lf 117660629778496) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7046995977) (lf 107764958036036) (lf 7046995977) (lf 7046995977)) (node (lf 13577380161132323209296) (lf 93465468338218) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013707411) (lf 981890282822516800) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 6863008549512073887796) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965263) (lf 7305649318299359805448) (lf 7583965263) (lf 7583965263)) (node (lf 141303956283577) (lf 103361072988220) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101715631349897) (lf 10200907800) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614297269) (lf 105012488110088) (lf 136901614297269) (lf 136901614297269)) (node (lf 1794139) (lf 8117414146134136815628) (lf 1794139) (lf 1794139)) (lf 3244301))) (node (node (node (lf 4630683653) (lf 3342675) (lf 4630683653) (lf 4630683653)) (node (lf 2214797329) (lf 8855364982673246896156) (lf 2214797329) (lf 2214797329)) (node (lf 12953559201) (lf 860288695306485802) (lf 12953559201) (lf 12953559201)) (node (lf 7047274567) (lf 9002857874867945439268) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093899) (lf 10940022812) (lf 112710479093899) (lf 112710479093899)) (node (lf 11142328850567594819598) (lf 14630748250) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 99740291179273090748661770) (lf 1099000917913403462) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577880243) (lf 97862441107506) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190675) (lf 684626316519211024) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447589) (lf 8855301948771138011194) (lf 103916265447589) (lf 103916265447589)) (node (lf 12470512451469747699730) (lf 7305757404690416893960) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1130536563082215610) (lf 107758045757508) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 12550627475) (lf 918817891967926296) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 105012756545548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029609626) (lf 6936714443421567451156) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490073))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 1351843) (lf 16107044908) (lf 1351843) (lf 1351843)) (node (lf 11953940561512599404548) (lf 122607492595762) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925291) (lf 1098968476817162276) (lf 1925291) (lf 1925291))) (node (node (lf 5301985295) (lf 12886237248) (lf 5301985295) (lf 5301985295)) (node (lf 16107700368) (lf 837769590141796396) (lf 16107700368) (lf 16107700368)) (node (lf 44535388921869) (lf 1004423677276291154) (lf 44535388921869) (lf 44535388921869)) (node (lf 16443662517) (lf 882806689014251576) (lf 16443662517) (lf 16443662517))) (node (node (lf 3691192343) (lf 9664692240) (lf 3691192343) (lf 3691192343)) (node (lf 31339772796967) (lf 8855365009061525962828) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443482261) (lf 74773770731528) (lf 16443482261) (lf 16443482261)) (node (lf 2105535) (lf 111056580640842) (lf 2105535) (lf 2105535))) (node (node (lf 86322065875085) (lf 8855364980474223640600) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227823600260169882) (lf 122605479264276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832738461) (lf 9002839851673342902292) (lf 14832738461) (lf 14832738461)) (lf 3326245))) (node (node (node (lf 684626317392527492) (lf 3375481) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540203047) (lf 131953475846196) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 882810542942093372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 7231952432688632627242) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035389081661512728584) (lf 131952334995500) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 8929061901273685835922) (lf 927853678659469356) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 13758931085) (lf 6272523563778688778248) (lf 13758931085) (lf 13758931085)) (node (lf 16577781975) (lf 9003002001051137835064) (lf 16577781975) (lf 16577781975))) (node (node (lf 31338296188949) (lf 7896125277042280857616) (lf 31338296188949) (lf 31338296188949)) (node (lf 1515577) (lf 860268901815189512) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 7231889365801174908940) (lf 135804116066455) (lf 135804116066455)) (node (lf 8658034753) (lf 1098999263142936668) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414157133615939732) (lf 119857237147676) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723839311917) (lf 909832139095752740) (lf 68723839311917) (lf 68723839311917)) (node (lf 942187) (lf 1098959680724205588) (lf 942187) (lf 942187)) (lf 3277113)))) (node (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 1826971) (lf 7527109337371195686940) (lf 1826971) (lf 1826971)) (node (lf 516143) (lf 1004411579695415334) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 7305739405685070168100) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 837759150552727568) (lf 1155085) (lf 1155085)) (node (lf 837765199679471754) (lf 117661435084876) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7047159817) (lf 107764958167108) (lf 7047159817) (lf 7047159817)) (node (lf 1990771) (lf 828760193340211250) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 1116999922857476160) (lf 12013756563) (lf 12013756563)) (node (lf 64325524299797) (lf 8043645206227906461748) (lf 64325524299797) (lf 64325524299797)) (node (lf 62127843434513) (lf 9002749773083725561864) (lf 62127843434513) (lf 62127843434513)) (node (lf 136905708437688) (lf 103361073053756) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 828746454143238280) (lf 102264782405656) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 1004384090159480844) (lf 106115288703129) (lf 106115288703129)) (node (lf 121510733439179) (lf 882782498684698636) (lf 121510733439179) (lf 121510733439179)) (lf 3375377))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 270353) (lf 981870488995971100) (lf 270353) (lf 270353)) (node (lf 9445602264933595545760) (lf 1004410480452206634) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781959) (lf 882795693897973796) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093893) (lf 927831143905607708) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745419407) (lf 810743593928343596) (lf 11745419407) (lf 11745419407)) (node (lf 113813212455051) (lf 1004423676739420234) (lf 113813212455051) (lf 113813212455051)) (node (lf 9224480056519836713138) (lf 97863514914866) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147925139) (lf 7084252365015470014480) (lf 12147925139) (lf 12147925139)) (node (lf 134702591025317) (lf 9150566947541339553850) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 846751503716155400) (lf 14430134419) (lf 14430134419)) (node (lf 114852675792889672658288700) (lf 945863679793578052) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 8043564126041450856472) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393267) (lf 1004392886789505044) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369947) (lf 6789203541226405904404) (lf 8389369947) (lf 8389369947)) (lf 3473693))) (node (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (node (lf 10773132750418740527108) (lf 100067235512366) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026932878448541828) (lf 1099000916571226162) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16846250155) (lf 1098968476817227812) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 14631067738) (lf 13892722831) (lf 13892722831)) (node (lf 92484965266054652776169490) (lf 864793387331960876) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535388872717) (lf 120959097602136) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443547829) (lf 909828285167910968) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893331) (lf 927820693310373904) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957927) (lf 8855401038958056620110) (lf 101717107957927) (lf 101717107957927)) (node (lf 134155184259220) (lf 666609716570521612) (lf 134155184259220) (lf 134155184259220)) (node (lf 2056383) (lf 115454627168336) (lf 2056383) (lf 2056383))) (node (node (lf 121506572230797) (lf 8855401009271242670104) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026781) (lf 990896931314827284) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 846758099712180244) (lf 1827023) (lf 1827023)) (lf 3326251))) (node (node (node (lf 83572548509828) (lf 3506553) (lf 83572548509828) (lf 83572548509828)) (node (lf 10847144912192639614982) (lf 105565330604086) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4765294601) (lf 105015977639996) (lf 4765294601) (lf 4765294601)) (node (lf 16175194319) (lf 7231970447087142141994) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956873) (lf 837768497676632116) (lf 9731956873) (lf 9731956873)) (node (lf 31339638579221) (lf 112158508154924) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523139655) (lf 630578719991365640) (lf 44535523139655) (lf 44535523139655)) (node (lf 2039929) (lf 8117450201319434911804) (lf 2039929) (lf 2039929))) (node (node (lf 31338296188937) (lf 8855364976076177129488) (lf 31338296188937) (lf 31338296188937)) (node (lf 35737953558553) (lf 1004393985495842824) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553853078) (lf 765688909446594572) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17249018097)) (node (node (lf 270363) (lf 810733698323677212) (lf 270363) (lf 270363)) (node (lf 68723570810909) (lf 1004418176631062564) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 7231889378995314442276) (lf 1990885) (lf 1990885)) (lf 3506491))))) (node (node (node (node (node (lf 1138821) (lf 3473729) (lf 1138821) (lf 1138821)) (node (lf 188431) (lf 981870486713892892) (lf 188431) (lf 188431)) (node (lf 106115557138589) (lf 105014367158308) (lf 106115557138589) (lf 106115557138589)) (node (lf 1892547) (lf 6789203550022498926628) (lf 1892547) (lf 1892547))) (node (node (lf 5033517067) (lf 3391869) (lf 5033517067) (lf 5033517067)) (node (lf 1035923583015338118) (lf 105565599039546) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973270537) (lf 1004411581708681284) (lf 5973270537) (lf 5973270537)) (node (lf 16040911023) (lf 7305793452179133595690) (lf 16040911023) (lf 16040911023))) (node (node (lf 720655664502898824) (lf 927843788759089210) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 29140480991253) (lf 1080983764853276716) (lf 29140480991253) (lf 29140480991253)) (node (lf 999912930287337614) (lf 666607517010395144) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66527500640313) (lf 891816087292264508) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84628054252200188107194376) (lf 1116971880747565072) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 66524279119897) (lf 105012487913480) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901719) (lf 828739303156154380) (lf 8120901719) (lf 8120901719)) (lf 3195139))) (node (node (node (lf 1409359877) (lf 3408207) (lf 1409359877) (lf 1409359877)) (node (lf 1826959) (lf 8855301932278463594524) (lf 1826959) (lf 1826959)) (node (lf 1581121) (lf 105014501244966) (lf 1581121) (lf 1581121)) (node (lf 1876165) (lf 9002839860469435924516) (lf 1876165) (lf 1876165))) (node (node (lf 42334217805837) (lf 89620398571544) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538124898341) (lf 131955220676686) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663051) (lf 108864469598278) (lf 1663051) (lf 1663051)) (node (lf 8255332435) (lf 846774591849726002) (lf 8255332435) (lf 8255332435))) (node (node (lf 15944596496403) (lf 1117010366271782998) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025331) (lf 981883683135504436) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436448785) (lf 765686710423339016) (lf 5436448785) (lf 5436448785)) (node (lf 8389615675) (lf 891820483728162884) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 119856968712216) (lf 6107144219) (lf 6107144219)) (node (lf 1116998273120780468) (lf 860290892316508172) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 138003407855819) (lf 76971720179724) (lf 138003407855819) (lf 138003407855819)) (lf 3195157))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (node (lf 10805780625) (lf 12214255660) (lf 10805780625) (lf 10805780625)) (node (lf 680003) (lf 122606955724842) (lf 680003) (lf 680003)) (node (lf 8121098345) (lf 9002902910864219226148) (lf 8121098345) (lf 8121098345))) (node (node (lf 918820095354028164) (lf 548908) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16174817455) (lf 837768490630152236) (lf 16174817455) (lf 16174817455)) (node (lf 8043708269824413548682) (lf 12818514000) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 112434676557187077582389300) (lf 846777890921480248) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10268876933) (lf 100065222246416) (lf 10268876933) (lf 10268876933)) (node (lf 134702322458773) (lf 927847084676726848) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443482323) (lf 891787498379329544) (lf 16443482323) (lf 16443482323)) (node (lf 1007727) (lf 909835982286176326) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569877) (lf 837753101896597528) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001260109995) (lf 1004403881905946644) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369933) (lf 9002812830075578630164) (lf 8389369933) (lf 8389369933)) (lf 3490079))) (node (node (node (lf 1122313) (lf 3506545) (lf 1122313) (lf 1122313)) (node (lf 98967120789636) (lf 100067638165556) (lf 98967120789636) (lf 98967120789636)) (node (lf 127008023109831) (lf 1004411580903374904) (lf 127008023109831) (lf 127008023109831)) (node (lf 16108044516) (lf 882796791798988838) (lf 16108044516) (lf 16108044516))) (node (node (lf 13892968591) (lf 1597564) (lf 13892968591) (lf 13892968591)) (node (lf 133603213615283) (lf 102262903357484) (lf 133603213615283) (lf 133603213615283)) (node (lf 121509793849541) (lf 134155384815704) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986667575) (lf 101162049732664) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 7600869285471334072336) (lf 14429642899) (lf 14429642899)) (node (lf 135802102669463) (lf 1080977168588996686) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106587207) (lf 738667310608580620) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445859000902036996286) (lf 1098999263142838352) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914654638221) (lf 1116976278794076184) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064438813) (lf 1004393987374891044) (lf 33539064438813) (lf 33539064438813)) (node (lf 1585337443753263136) (lf 882786896731209748) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3162419)))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 1319063) (lf 6715398554930970476572) (lf 1319063) (lf 1319063)) (node (lf 105565801365660) (lf 1004400584578973734) (lf 105565801365660) (lf 105565801365660)) (node (lf 1925283) (lf 801730898994544676) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 32438747504683) (lf 12483264570) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436383241) (lf 122608700489796) (lf 5436383241) (lf 5436383241)) (node (lf 13577380161132323209296) (lf 891806191687614506) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5570453523) (lf 927847087293972544) (lf 5570453523) (lf 5570453523)) (node (lf 33538930286613) (lf 6715425586424339398702) (lf 33538930286613) (lf 33538930286613)) (node (lf 5436465229) (lf 6272631650169745866760) (lf 5436465229) (lf 5436465229)) (node (lf 113643749955258445145505848) (lf 945859281344397372) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 88520954912905) (lf 8043483061248158040088) (lf 88520954912905) (lf 88520954912905)) (node (lf 11511308765289750364184) (lf 105012487979016) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 729113) (lf 7231970430594467725324) (lf 729113) (lf 729113)) (lf 3326211))) (node (node (node (lf 2483134469) (lf 3162451) (lf 2483134469) (lf 2483134469)) (node (lf 2214830097) (lf 918820094212669468) (lf 2214830097) (lf 2214830097)) (node (lf 11806492703664705601568) (lf 105014501376038) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15369543845) (lf 846766895805202468) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017453136196747268) (lf 963877532842246168) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1351112876580225036) (lf 14362312790) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 58829979639883) (lf 1004423676470984774) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443662547) (lf 9002857882564526833714) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182836931262867980292) (lf 7895891089861657165840) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 99517816152213) (lf 8855364996966898057270) (lf 99517816152213) (lf 99517816152213)) (node (lf 7583965201) (lf 828737104132898824) (lf 7583965201) (lf 7583965201)) (node (lf 16846250203) (lf 909834882774548548) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 819738698689380376) (lf 10537361547) (lf 10537361547)) (node (lf 1531963) (lf 945860934504169484) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 76972793987084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326229))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 319523) (lf 13825065004) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 1004410480989077554) (lf 1728707) (lf 1728707)) (node (lf 1958123) (lf 90165859713060) (lf 1958123) (lf 1958123))) (node (node (lf 1140973575) (lf 12080144436) (lf 1140973575) (lf 1140973575)) (node (lf 16107700398) (lf 981883680853491756) (lf 16107700398) (lf 16107700398)) (node (lf 1679437) (lf 134153237332048) (lf 1679437) (lf 1679437)) (node (lf 13724936103172250566708) (lf 7305793459875714990136) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12147990677) (lf 117657408552976) (lf 12147990677) (lf 12147990677)) (node (lf 9002857884217955877012) (lf 1080969472007602240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443400341) (lf 74772696924168) (lf 16443400341) (lf 16443400341)) (node (lf 2105591) (lf 945864779305205830) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280076) (lf 918817895189413912) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029098) (lf 1004411578487455764) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853197) (lf 828743701202665492) (lf 14832853197) (lf 14832853197)) (lf 3227941))) (node (node (node (lf 84122371432583) (lf 3309941) (lf 84122371432583) (lf 84122371432583)) (node (lf 1026919682161262724) (lf 113261777895476) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 963883583311200390) (lf 105015709335608) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16107995340) (lf 6936777505910978658346) (lf 16107995340) (lf 16107995340))) (node (node (lf 82209907356971112272592904) (lf 105564055535660) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8929061901273753084066) (lf 1080969471201902636) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121509793849485) (lf 134155384815720) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712130743) (lf 101162049798200) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026202252887867526) (lf 9150449830861283524624) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 1080983765658763354) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419557713690646) (lf 6272640659568023879692) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8658067521) (lf 120953259130968) (lf 8658067521) (lf 8658067521))) (node (node (lf 121508719730829) (lf 102265050841116) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221977629) (lf 882810541331480612) (lf 35738221977629) (lf 35738221977629)) (node (lf 942181) (lf 1098959680724140052) (lf 942181) (lf 942181)) (lf 3359031)))) (node (node (node (node (lf 1204363) (lf 3424585) (lf 1204363) (lf 1204363)) (node (lf 1269911) (lf 810733703155580956) (lf 1269911) (lf 1269911)) (node (lf 532543) (lf 1004406082137194534) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 9002812838871671652388) (lf 1876069) (lf 1876069))) (node (node (lf 13624369291) (lf 878287698908119056) (lf 13624369291) (lf 13624369291)) (node (lf 102816082649227) (lf 131954281152576) (lf 102816082649227) (lf 102816082649227)) (node (lf 7047159889) (lf 122608700555332) (lf 7047159889) (lf 7047159889)) (node (lf 1657395039200673872) (lf 990885382684606506) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 14161191059) (lf 981891934036115520) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 7084369478396991160372) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436465169) (lf 738665111048454152) (lf 5436465169) (lf 5436465169)) (node (lf 140754200477940) (lf 1098981670956695612) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 6789122479188201341064) (lf 95667712540696) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288719513) (lf 122604674154504) (lf 106115288719513) (lf 106115288719513)) (node (lf 51133398278219) (lf 846753702739410956) (lf 51133398278219) (lf 51133398278219)) (lf 3260685))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 4362346521) (lf 9150512887853136592924) (lf 4362346521) (lf 4362346521)) (node (lf 17248559293) (lf 1004403883382341674) (lf 17248559293) (lf 17248559293)) (node (lf 7047274535) (lf 7305793448880598712356) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720901) (lf 837759151358033948) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745452199) (lf 136355548954736) (lf 11745452199) (lf 11745452199)) (node (lf 99740291233316286277107722) (lf 122609103142986) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846315731) (lf 990889780731052082) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268876947) (lf 85771570872336) (lf 10268876947) (lf 10268876947)) (node (lf 103916265447573) (lf 9150449853951027707962) (lf 103916265447573) (lf 103916265447573)) (node (lf 12470512453668770955282) (lf 846751502105542664) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727329235005) (lf 990899676335702084) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111123) (lf 963853888912719896) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 122604942589964) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 738671708118220820) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522841))) (node (node (node (lf 11208302727) (lf 3342691) (lf 11208302727) (lf 11208302727)) (node (lf 1368227) (lf 16643981356) (lf 1368227) (lf 1368227)) (node (lf 15369609413) (lf 990896933328093234) (lf 15369609413) (lf 15369609413)) (node (lf 16040943819) (lf 9002956954059747770404) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 13825761358) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 864791188308672556) (lf 1466419) (lf 1466419)) (node (lf 51132458688581) (lf 122609640210514) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712114405) (lf 891813886658396216) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838675991) (lf 810727101253910544) (lf 5838675991) (lf 5838675991)) (node (lf 93694038668630720082395158) (lf 9150548943038434689100) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443285653) (lf 1098953083654438920) (lf 16443285653) (lf 16443285653)) (node (lf 2056439) (lf 990902974870585418) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186389) (lf 9150512885654113337368) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548349) (lf 1004418175557320724) (lf 1548349) (lf 1548349)) (node (lf 121510666272924) (lf 7231970434992514236436) (lf 121510666272924) (lf 121510666272924)) (lf 3162407))) (node (node (node (lf 79174032212100) (lf 3424633) (lf 79174032212100) (lf 79174032212100)) (node (lf 56628540137479) (lf 136351522422836) (lf 56628540137479) (lf 56628540137479)) (node (lf 5436399685) (lf 1004410481660166204) (lf 5436399685) (lf 5436399685)) (node (lf 7449731119) (lf 828755795293700138) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035389081661512712200) (lf 136350381572140) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1482805) (lf 963882476215304236) (lf 1482805) (lf 1482805)) (node (lf 14832738445) (lf 6936606350433440595976) (lf 14832738445) (lf 14832738445)) (node (lf 16577781943) (lf 7305793462074738245692) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 8855355968876922372112) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558581) (lf 1004384089891045384) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 765688907835981836) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1056881)) (node (node (lf 8117414157133615939724) (lf 131951865233436) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723839311901) (lf 105014366961700) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 990873288862040084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359035)))) (node (node (node (node (lf 1597587) (lf 3260747) (lf 1597587) (lf 1597587)) (node (lf 1237135) (lf 8855274910680699322396) (lf 1237135) (lf 1237135)) (node (lf 1581247) (lf 1004413778718703654) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 828752496758816804) (lf 7852564549) (lf 7852564549))) (node (node (lf 42332338626571) (lf 864780748316999696) (lf 42332338626571) (lf 42332338626571)) (node (lf 1053944579064422562) (lf 119860458373196) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12101532535098593296452) (lf 122608700686404) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 8255348851) (lf 828760193877082162) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161240211) (lf 105564056027200) (lf 14161240211) (lf 14161240211)) (node (lf 64324987297813) (lf 864790092823658548) (lf 64324987297813) (lf 64324987297813)) (node (lf 663629) (lf 6936741458422261956616) (lf 663629) (lf 663629)) (node (lf 140754200477880) (lf 1098981670956761148) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 828750302635278472) (lf 105563317338136) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 136902151184565) (lf 860277698176778252) (lf 136902151184565) (lf 136902151184565)) (node (lf 138003542139091) (lf 882782499758440460) (lf 138003542139091) (lf 138003542139091)) (lf 3457297))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 532513) (lf 1080949680798302236) (lf 532513) (lf 532513)) (node (lf 1597507) (lf 891817740988891178) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 9002893903664964468772) (lf 16577781927) (lf 16577781927))) (node (node (lf 702640716170477700) (lf 927848736091652124) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452263) (lf 819750793317302316) (lf 16040452263) (lf 16040452263)) (node (lf 129207314784459) (lf 122609103339594) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007157) (lf 1098976173398622258) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657349) (lf 8043483056850111528976) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025301) (lf 1116994970491748410) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309248211) (lf 7305793433487435923464) (lf 16309248211) (lf 16309248211)) (node (lf 14020102025499227422780) (lf 990899676335767620) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8043618171440365453450) (lf 7896017195049270280216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399583387) (lf 860278798225293332) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869853) (lf 6936777493816350752788) (lf 6241869853) (lf 6241869853)) (lf 3490077))) (node (node (node (lf 11208417415) (lf 3408241) (lf 11208417415) (lf 11208417415)) (node (lf 10773348927599370608674) (lf 102266258800686) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1630279) (lf 860290895269298232) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 990882084955062308) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 14631329882) (lf 11745222795) (lf 11745222795)) (node (lf 92487031301390908245950482) (lf 918836583665713196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132727140365) (lf 122610311200856) (lf 51132727140365) (lf 51132727140365)) (node (lf 1117027414004498612) (lf 909828285704781880) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10268893319) (lf 981863889644126224) (lf 10268893319) (lf 10268893319)) (node (lf 101717107957911) (lf 9150548944137946316878) (lf 101717107957911) (lf 101717107957911)) (node (lf 134154513055892) (lf 6567779557548658819084) (lf 134154513055892) (lf 134154513055892)) (node (lf 2023663) (lf 120952453791824) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730843) (lf 9150548914451132366872) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311931) (lf 1004423673115541524) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241853521) (lf 8117414150532183326740) (lf 6241853521) (lf 6241853521)) (lf 3391789))) (node (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (node (lf 100617059360903) (lf 117659958689846) (lf 100617059360903) (lf 100617059360903)) (node (lf 5973352519) (lf 122608163684412) (lf 5973352519) (lf 5973352519)) (node (lf 16175194287) (lf 846770193803214890) (lf 16175194287) (lf 16175194287))) (node (node (lf 88520417976457) (lf 878307492533633076) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325255864371) (lf 963883575726948396) (lf 64325255864371) (lf 64325255864371)) (node (lf 12322920481182758551566) (lf 630578720528236552) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 70926621122665) (lf 882808888037507132) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 84628054144109948558278664) (lf 9150512881256066826256) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 66524816023607) (lf 882810539452432392) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798001593970114710) (lf 6789203536828359393292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249018049)) (node (node (lf 270359) (lf 819740897712635932) (lf 270359) (lf 270359)) (node (lf 68723570745373) (lf 105014367027236) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876163) (lf 765702101975515172) (lf 1876163) (lf 1876163)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p30147 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x96414e42a184b20a8214fc259053d1176224845c8b5f17642d744cd889a1332262c44d09893e0e12d8f828a0f177428345058bba1412285c5dd0a150db6211836c86e3108c1b8437388460dca1eac42107a90f3e21083ce879b10841e6428984ae0a22142c25705090a2e12b828a8547096415142ed84b60bb2178c25b05e1150e22785428507095c1414473889611ca2bfc5db0afd15f62ed857c8af7176c2bd436b88460daa1b7c42306dd0bd612d82f485df096c17742f384b60bca152c259054911d6225847488e3112c238446d889611b2237c44b08dd132622684c88997113426545778bb615da2bcc5db0af110f620f843ca0cf19f47c445b78bb216da2d9c5d90b6516c62ec85b08b6b17642da4f7b889a3dea829c44b20a541361cd904ca0cb18a47ef502784b2409a800c62d200109b612a826c9f5f176c7d741fb84b607ea7ddc4231f75418e08582df200a04ba830c4f30cd9417e0c0905d90961ece43c87b2a0b7050c0cc47c58f8a082a82cc163207e06623f8c8790fe1415e15c809105414156133886ea0a7018c320847481c7038c06f8020a0a300342ff8f9aa09f181c00a8286a09b108c377816106dd412e3bd85e4a09306ec06b82288f8320343e0503d847e40f2823c247032d34ee211816106d5342e425887790f221da680cd01133e0dfc4cd4d0187120e0453e4cf19a7634040e381c919e1340668581c31a0134ee6828cf7038a34ea822c057208700ec0395041856e0a7a809c62f202540e681c89aaa05f113c224855e944340bc5148a2107b6282a81fc5db1f1640d437a857ca07b1dec2f28fe11f0940be8178af107ba2b921e8c42107a140ee1068217032d1f763ff87dca0732a641be8a82a06f0044039503580ae0a22819c63f0c761d9a16fc25305bd40c61208196a05f0f9c1f98b36a05b18a47cd4791908a1e427bcc7630ec23de2815c247033d0f4e21083d2a05306c40fb50278cbe026415150258ed21b0c39e426f84aa18b4198826ea0471a1c3418614a04309440408294a03f407c7a084891e51407e24a847d1ea540763ab874d0e3d406e0b1857aa033083410b8198a02f094404382949027211440947ad841a085c0cf426d8c5e012c1364267908a1eb2021c04304cd405631286de8f5f1ffc3d7501380963e6a808c6030c0a1cd2807c5fb0bfa1cd27c5c6411f1540363ae87590eae0a041b9821f058510be3b68417047e0fd4217500b8cea1a4a804c76f0859401e3bb852f0bcd400612a8347200140163f387a4a007112c2ee85db08e91f9e44087e6a003011c1364fff848e068606e8106833b067410781a09ffb04842a1435988360d627eec4171fb93fee225805d01ce11d2263c08f098d3fe62ed866f004206b411447e191221f827fbc213044a041a0e5c5e703963fd64248ff391121eea7f8c2490193058c0cf40c5818a001c064428784ae0a1a7f7c08f09913e2e12b8f8a9fdb069c2cd45098bba039c2844feb811e132a7f4c72b0a7e16ca7f3c6530cd13f9611f8fdd1fc7179c7f0c809109f21444274fdf80863e6a7eec23f08613f6e0b08249072e067a7ecc72903560ed27ebc4210e6219e43b34fd58bb2108439987669fa7012422e4fd1808e158a0fdc6bb02420bc20fcc1f9041a07ea7e7c30b021604ba390c61d04c51c76390874f0e391ec641b88910f613f361d7840e9f97189c7e4cfb91da53f1e01c810101853f16126831b054e099222ac44108a93f0e0b8812c9f8309040cd41e7817e07540f0822881ff079c07f80be9f7f18042fd82a09f7b090412484089f771be40b6836e9f733bbc2468ee2831f063c0c482289f6f187c01a84549f6b1ae439982f29f6704340974fb18c420c7c1324faf8df205b42bd4e4d8466082c2f287c31122211a724c4470d42043429b4bf9825e274e3e887ab90b61eaa40dc81b11021e4a4dec04508b909ae0ab86e1030a1c3c3da885110f901f604680be80f701f4002807a81d7023415b82a080d3054400b802b020602fa015c113022208a2012c0cb01d2034c03480eb01a20094015802904d613d401380231b6e030c047808b019207ac2a6814317f239247288e4d0b62165c4e98509137900ae135802a804b0094135c255004618a413545098d1214227d6c5dd0d1214327bfc25b06663dfa7d5c1610726065a7d4c5dd0a113e9e440881a9f4b18b47cc47db91021f6a015c02b005238e242cc433075920ce0b182288f171e2c41947898f1221627d1c2550676099a7d0c81d10e620c23ecc7d911061fa27cfc8830fb13e7612a8266804b00a40128d649f37095413547d791021f5a7ccc25504dd3e5e2f380f71f2b21343cfc8650f3d3e4e12180b703e519be0b3816b004119ae33785fb0cd53e460b4816500413e3e0af815d00413e3606880f49f17018c1444f898bb212e42844f878fee22444424f85882e10ba7c1c325022a0bc27c0cf81070a0ddc5414f8195320dec53e4f7f822a1ac41784f7d841e085c0fb49cd939a16145ab4f7b835e06cc2654f7983b207941144f7788f612542488d4884c309341304ea59d4a3dec7bc42f99eee3df417c830d1c1d3df675382fb1c593dee7bd8e3505f63aba752cea506220be41868e169ef70bfc18a8e089ef33de4752cea5060a0c6c7034ea59c4e0c047524f799c323a6c1848ecc9eef3a7470f83011d89) (ReplayFast.packedGroup 6 0x45a629c857aa2c7458c0db82ec84fb014413e516383f6458c17751678cba0a8a8b2c129045a07328b1c6b90b654586415884ca2bf102c0fa515d835a04ec0f9515b822a0bb28acc16d0af9455e0b1857ca2ab1794839873ca2a7150c2b0508b8eda422a8a8c44f089a16c28a7c1b103e93f162ea821702be057485890e71f8943be0088150905343bc414514d836e08a28a5c5b504323ea28a4c7c1039d451e2e78842a19b069439390cd039d42a629790a8a28b010405f47bb8b961eea8a1c2190b69450629c8faea22f108488b513f807640fc010513da07e01ca89dd0730bc944e632f8fa8a26f18f42395135817619aa899c161033544c631682689f7f3e7413480071f7d44be079879f109a440a7fac3ff1fe944b641f8848a2573e140e791298f7e2022893c0d301e51e8e33980d30f453fe605b8ff8a24b06b40d78020a24706cc0fb51218482050c80c81f0a23f06b409d81f4a23b17a482e8186a2371bc43b35119895213fe33b84fea22f1cb41e886b58d6a1d9a88ac6770565444e1229028a223011c7cc510f8f121f32886c809109e17a2885c73107a5442629c85b30eae15ea883c0d10cea1e8a85fc3f7217d441606880f2a207172c3b685e6a1a70fdc8695101834a1c9c1db50ff8caa0a7a419c5db106543f63b790fb9f0a1cfc87cc857100543de40c884ca1eb04fc0998020a1e70a3c1db50f1a0ce12e407280e10b62150401050ef907215ba876c06b01e943ae0a1819ca16706cc859509d847e4272847d08f0d2543a611e806b0b1e17a482e8184a1cf02f40a681f2a0171ddc8059006a1cb1f5440a50e380d6163c07b90e19f2a17a2394c7290952166a86fc42d211a061286ecf9106e1436e06a85009feb172c7fa50d38462172c86950d98e6616da7fac2330a5e02848038ff5109a08143cf80f2a1af160423090d58dce056c2b750d38a5e4272868c16106dd433e7c290a701e5433639f87c18f822232865c1ab0e520eda3dec1cf0f7a03ca864c211043e0662863c16106e1431602b8286a1871db42e3908aa183055c0c250bf8ede3e1285ec1b30b6942ee3208472a173086408350b78e4a166a85ac7ff111542ce25c85b49feb08cc7fa50b18482050c0f950af897a026a856c4b90a1142a63b590a9200d422639388790cea0a3c42e87e10fee4224159484389721ede0de87330b691a5e3db88428d231a5c3a28690a1532124426885710b642a2855c7791f0942a639f87470d25429e3d08808a14b1dec7c250a38a120b42850c03d1f313fd68038ff5039d427e3c287a5025942763bd8fe31f09426e3cf80f4a13303748335097a11e1a5284ac85b0d29424e04780c6a123073c7fa85e690d3202c434508fa10217a2846c7b51011422e80585e6a11308141db5087a07e01da842c7270e7d420e2f39081909e219a15ac67705691ef63cf87bca0ff1e2c408507d8e4a166283dc68d05a941e601e8047033941de27b80c4a0eb087c0cf507390ae2122838d00720df3e5407a506d8866104a835c0bb03e54166392873ea09318a41345041812202647d44f97847a149c0528f96a07f014c02a8228a0731db42f2900b9092215c39f47a381e61a4c3d18868a01319f42854fe5801e01ca7e7c24120b53f1605a80209f63034c07a4d01807a3e72449c76d1123172c2f2488f851a0eda444c1210d760bca443c8570e8101a6020806883cf01040f3488384ae41620e5c233039509ae2c5826a9103095c81f48798ed6402a439c4171fc921b62ec904890cb095c82048639a0240e2428c417201121160198fb0908318847e24721849a1c8207fc03901fd203601a8fce81d7096407542dd84a60b7212ec24d04b910c620b843085671074159429584a20a52149c25105250d6e20d835a84fb093c13e4279849e09e213dc24f04f50ad620e82b4896b111425a435788360d5a1d9c4190765098e126826284bf093412f4265849a0992170c25305c110b620b842c8857105c2154429882e10a229ac4470a691f0e40687c29017203440547b7901a1eda3d1c80d0f45082e428820a8f7f21443df482d90a220b23ffc85110811e8642887a08f6b21443da40038ffe000a3eac7ff0fa91e6e3ff879a8fdb1ffc3f6478d908a1e323ccc8450f31216e432886290572194415481990ca20623f2c8650fc920e643c8838902f21e440b48579112221a41fc889107d208e44488228ff322243fc47df91121f7a3e4c8910f911e3e448878e907b224441e4837912220da412c89110491fde44887f68fdf22443f7485590b621b23fac85b0fe92076439881c8f2b21cc3ca47f391061fca2fbc8810bed1e164408784905f2204417474b91261d2a3e4c88f0e9517de42a85f68f8f215c2fb420b8f8e082a3e1c7c904151e3e3e1820a80071e3c001478d8f1a000a3c3c78700051e163c280028f7708cc2f3884911121eec0d281cd110e1c9c39e884711221fdc18583b588320ed21dbc419076d12ce22284b2896f111425b4537888e14da82bc25920ad412e11f904aa06b095c81a501b8bb6406a021c2550085401e11e90069fbb1dec7ee50178c9a405a263c44d098d3ff635d8ffc9fd711347f54fb788823eda7dac25b1f693f6620c8fd89fdf11347f74fd388923f4a4dec44913793fa62ec8fe8a0d3011c7d142c3884a0b0a134c25504d114362ee850c853b)) (q (ReplayFast.packedGroup 6 0x1f2c3f38b13184e05ec6088339064e305460683dd05c21aa42a38c2298170d1c8eb8be497432e841a38be500662c3c17b91d704c92e861a38be50842107c60c91f7182a302c1548ba103de103a903cc270bbe30828fac1ef0842107c2074c2f8e021b2a5bdc1c1081d2c4e589841f14952c4e6178b0f08421d543b18425083e30648fb8c1518162dec5df8337068a304461887190e062cdc1478b1296f70d1c5f291f718160aa45d08425083e2804902834717ca00cc8fb8c0b18323054617861d161e0bdc212841f04c61f2c3f38b7b06720c846188c0d23fa0b841478a6096f72dec09282210426107c608819723e947f635191fd18194816086810b18463034901c4210846480609086bb05e947fe01f845ca3fb1084211869d0d420bd40908c22a3f309743e780ac98330d1c5f282a723f10d1e832834694030404166480d884210948e74347901a304458784210eaa1d8c212841f068e0d0c6188c19140230bc38c8703166e2c4c1478c0b053e0a742fd91fb800e3e6a8fac177133d28065d08b0f068e0d045df802d068630c41948c0d101a304417b8a0123e930665d08b0f068e0d045df802d065230341a18c31101a304417b841f140247d45254a01961e0d0c618861f18310d1e5d08b0f0842084c10d841f182a47f48fd8347177e07c40e18a0114060f7c50651fb974230548fe8213043647ec5df81f1038627a28fdcc31174247f44068c11161e1d543b18c2f0e321c0c210841f144247ec0a089b8a3fb0aac8fc51fb8846107c56ccaf106fa2b62406cb0f066a0cf4191833b182a30c46068bbf20ca2e844068c19a0263062406c1c30d46042c58782f7101a1e943f382e1076247e660591f78842109487f51f58d46042c8fa82df0fd61f9c133886b025a0e2436551f586fe0df409690550d9547ce0f48408a3e31ac417751ef87ba2c6a8f6c553183147ae04080ae8f9f1e543e751e983e2070c8f2ca1314220f7c50b51e18842107c20551d38e0229da8e7c08d0539274e09689d30e41472e0198b17825a274c13149c382f604b24e0c9c10b7a270a58acb1704c52c3e58a8c0d23962c3a8e6c265162f1b2c42a87d0962b2c5c5f284210846109420f8b0f060e0bec1808bbf182230541d28193081207a47fb82cc961f108c21291cd161e108458a8ac5051e43fc6054b17a262479c606826d1832473c8e68423083e30c48e98bbf23c200d48f28b170d460b7c3f587e704ce21ac09686cb02e20e241d28c10a3cf108421182ef05da17f40048f98a3cb472c1858c0ca3a730c42108423083e456c8e98c0d05fe30448f1d1d1074d473e8e78c2ea3bf30ac2ef8c26a39f187430d8be504da30628e6d1cd17ca473c8ebc61d185d473e211841f23ae0e948ef8193177e47848e68be5006605c48e7812d0f561f4413291df239a2f942108425083e0b340808ba1055a102c60a51e18842108c084810b05da30328efcb7b185e127461351d7a3ae1d543b1871b23be309c61085df0aaa30aa8efd1cf083e30448ec82210426066a8eecf95234947664cc837d14d547368e7822104264774800862d177e3e6401e8b7b239a476460851cd8442084c211841f239947768e891d6a3b71d543b18718a3b3065c0bb8998a3af473c211841f14ee0e9c60891d586fe29aa8e9cc310846107c61791d114ee0e9c3818c10a3a31d543b18716a39f472c60684210846107c8e78be505f60c1c1808c11177e30541d281430819473e8e58c0d0eaa108c3b1841f239e30c417f8c110e2e0e9a8e7d1cb181a08841098423083e40043168bbf1f320bf401e8c11239b06641d24fa5807a3e928e5c42108460bbc176915b0bfa1ac40048bbf1f3230c418f8be4a39305240cd51c78846109402b8282a38b0fc4428441988321c9c3e451c38476433a8e0d0e504c11ad635c86b4a37f00cc12e51bd8c5626f28ddc6e10b0e1c2227fc0d509fd20ee0b18198905702ec12181f68e8b034c41d88371056211c2808745234946e60de87330b6545563b69154a23b08e4035852b223946de06b80d9004146d60d781ad236701c40378020a14f429c21851b1834a46be39383b4a35b1bdc1b951ab8eda16f42f34f578b7612a42878f56a3531dec8d25127847a146c89351a78c4e199a8d2c23d0a5617a2880c3ff051e44028d1c2d723431afc1a750cd87d64332347c7490d1d2d962948b64946b14a42898a34a33f08cc2e5908a86b70e040aa86e306b535760e381c91ab946765038b0b0b7e2832503c5bd0b96281a8cdc647157546662c6858116d216f45b651918b1e46428cbc16d0afd264e2de8992a32b1c948455193847206128c8c58d13bf16044ef518f8dc21c2a4e6c5911399046e08f811b045128f62e385c90b7628f28c6c14f03e1462e0d8840503e1462611b83f10ede0e0c216497f8a4e143c4bf5187884206c4114518583620f4a8c1c72716e146060d984bf0b69279e4f385bd13c5416e1208fc520b545fe2ea90e722ba00825b2c51316c939be1478e6ea2730a843409138a2fb1a24073850aa15f0384857517b87b60a3c865517985ee456c7524e6f85b239ba8bbc3b71f0a1fe44015175811a45ce32a82a0a14b08fc85251718432415c1e9516f814608bc293912ea2db034c117851b225d1e3e09b8147004105ce11e80f50f3a1e7c3c7884d02e617a28b5c039017d) (ReplayFast.packedGroup 6 0x2fba152c26716f604ba135cbf709162ffa105c2790be60b7a036c421084601b4105826b17de2e7c34f82f7054a302419986b1065a2eec17a87b90012005c25b8bf7017e04042478b78896f18945dd80350426086c0e081f5025e13dc3d5881108aa19b45fb865309a22fd2152c06d04d62e7c152880d17d10a96036826b17de082c5cf869f054a108421182f50212480c5fd86a1096e01b4901826b17f61a841058b9f0d3e0bdc5f782a518622eec210842305ea00240848017006a21045ca85950a6e20d43d7879090832fd442088111f6e13445fb4841806a1eac3c8c12f0382031a152c79124062fec350860b054a2fa450084b7899e13dc2788c0317ea021c32685970a6e3e8425b4791a4062fec35082f700022fac5dd832b17da2c4c40888550d9a1cdc60184f714011a7e90184210846456c17786b10d3e108420f840903de158234fcc091776084c10d8bed063a280427b8c0303ea1cdc0e38a1684d7105413590651771105621084230d620cc4177426b852241941358ba5065f0c8c8f342918842108c197915a84d7108420f826b0652102a135c21304362e9c0f883750d7e10843aa8763083e2ed438c87031441082e10586190c3e3272105c06d0416186c676861b0842108c35882ef0662301a105c2d717de30641988ca080db0b5c03686230c422ea460c8ca105ee0c9c1968333101a318c63a8bcb187600cc3dc82a7237e1f4c133812d02f63252036c06d221d05d600480170185021600780c280db0214148806d04162e6a036c28b04d603a4042803705220c4c13187d30fa2099c3c8885500da10540ba828b006e03a418982630fa61e44036881304ce1a7c22a47b98212336234fc4cf062600dc08092030842108c5c58b99021a1ac409782f50382002400b80c682eb480c2108423083e04045c5810d0d423ecc09686cb0d9a05d41c083890d3e0fac594469f8d7e480c16b84210846107c1c08389165206942b085b9039e1ee43fb83b523621a7c3664415806e0c4c13187d304ce480c5d7810d025a05ec5d8426b810a0a441358c69091631aa135d2030182157a105c10116ea123c5e940c18842108c358832705dd021614880c124060b5c5d48c91179600cc420910f175a2e1c13186a1021a111c145824f082a1f2c3e987d1105e099c42a85350a6e3ecc09686cb0d9a162c37081570e4a17140d3822d0ed21c3c135887d00a21ffc1058785010a166a5c3c0e900662ea45c3828a975b03a416b884100660a2c60c8ca1064e318c5c3c2630fa61e44036810116fd01b6028817700d9210617b8697863e3062148c0c10d2e327213ac275052217da34bc4230842456c17b80370d2e21c43ea82628d2f108c210915b064a0bdc618869d1efe1a5c5dc8ba50d961c145d84697884610848ad832b064a30c43058f7f0d2e0a946768841186a1c1462248419082317c3828c7c908300dc42087d310262c4e22a84cf140317f4305866c854b108421282a48d2f108c7bf842122b60bdc618869d0d9633942458cce818310842118a01006e03047bf8c3122b61a7417b83250e421f4442a848d199e31a42e1c7030d95030650080c1091a2f4a060ca01006e110414586372406093c63887210f961f4c3e88267102621540608fb7092a12342488cc5105e04343508fb3025a17dc29a85370d961b34116815709561c942e18fed0e061a5c0c240c1818212345d640c1818220342468c42818300dc39087d31026099c5898c89021204bc22a84950382133c24680c096271f4c4098267051618dc2108423021a04bc22a84950382133c2468b1305ea03060048017018204045c34b138d3a1ac45894c718842108c20f82f7063e0c6417786b10816320a589c4410516093c3e587d3105e17dc40985370c9a11542ca8cc1099e2c4a5cac4f1162528065d48b9514022dfa608c1011f8601d2500c425083e28025cac49b19190d1e2cb84b6851731c414584f5068e471c7fb910e97072ea41548c3a85172e541a3828b1706019c6538c8497072e541a3828b170630441a34b95868e471c5ca8347051632c42418cca990b2dfc2448c84994f0d1c145847d091e329a66cc10d19131084211920305ea1ac466c4beb821604345f5920317f5303604080831876303464451ed862a098a8efc149032d47661c0838915ad475e8eb861d0c362fba8ebcc9d0c46301a887c425083e0b327f7c5f90c0619a2638c347084610941428c6f8bf2180c3364c318842108c08a82f49857194c7f74c27a3b2299a611c423083e478a610d10f0c9130662108423194247c46264b8388f612545c142a5811a0a9260ac081015930468e38b7e9707471c5c14c0d88421094605c65f01320a925f2c64d096924ce4c085851265274e085830713a51e363c687d2977f1d7410d854b0aa216ca145c423084a1904031828a97432e845df8ce50e0633825dfc7070e0a33b25d0cc6b18de1c046384b138ca63faa1a3c34723be30821a3c347177e47b4610848b184d2c3e04187d30f3202ba216c05908e50d6e043864d096d0d1e902920718562e843e587e70fa2215458782f7068e2f9401987d304ce04bc0968c0b06b63064618435b962608c458782f723fa1b3436583f70ede0e2460a842d1822201419087f1181a0d6c16f4c19868e2f940199205161e0bdc9038c2b17421f4c133812d025e))) (q (q (ReplayFast.packedGroup 6 0x2f245e381c917b61c1c50547938db60bdc04184db0bb21e4c3e5875b177a0d0c19e8bc9178e07240578031179a152c5eb8bdb0b2e1c1c51d475b8c3a00bc132425180062f4422189790f96203c3ad825105ee0d0c5de802f0e4109465ef809d042a08740f984430eb618942088413075e09445eb87ed178a0ee45e182a904d22ef23f6c597021e1aa443f883510621fb440e82e1068e17b45188bbd05f610cc5e34a319f32008c02589d917991d6e312875a92f318944bc875b97920aac1568bc3177a09a432a86250eb6087419883d123f60a8a4bcc82f0c4a027410a821d03e62f445ef856706860cb45de8bc505522f0c5cd84f90a962f5c3eec59710fd159e4178fa7082209445eb8597068e21fc3268bc507722f0a128c54b179a013e2488bda8007110c2ab854f12f2273404082510fba337c66a8cbd1936111c326861b0062136422a880f102a1f6c4178a3113ba316408786a90a6a000c2fb8567009e18c48018cae94631d6c10e83af07a6408464182a918091f7622185570a9e25e44e687dd131f32ec2ef8cb68fbb1d6c10e864d131e324c2cb83471042207c3ee878b10fe313c4ee83af07a6408464182a917e1263e32684db0c3600c422a880f1f4e0d1c8008bfd0552263a4f3c3b1202d2776358811506660bca4e6cc3d0922311a4bcc55712f1263e017861d238125e604e862509f22e6a499c62316e924be00490368f53194c266444399c6110c5188c9e8887110c671855113cd1e56350898f1f65110e3ca8c9f0886133c6388979197d1e566668443099e1e545db84d513b91e5622184cf125e1d4c2ed87610bb217742638cbf09a633ac2a28fed19c61c5c6768cd7172e12a46678cb30ace1e52221cce30886331464f892f0ea61d8438b84f50f51110e6778cc5193e2edc4998ce30ec21d4c38b8ced088632fc49784e90f5305c42ed89cc8887333c659892f088633ac2a28cd70ace1ea427e8ccc8f53176c2ee87958b222d7a221c083199e32cc221803f089224bc0b885db0bb2165c66b8ffd0a9a316c5f182530616042c01681c5025e1e943d487850f2a013c05580e900e528ce2ec85dd09fa165c51949338ea61d846718717172e2edc4978171044e176c10a8ccd020e03b44994fed925e154c671817917c53ede11c87730bca3e86685870e9f3f13b46384ced925e1d4c2ed87610bb2338c38b85910b0a2da2670c157047216143b6905f0bc9336602c9002999f176c2ee8c5e998f13d44de4cc599c628c65188479196533064f2855896bb136422a4b5380963e624f3c9e719d52bfe2ec85dd0132197c2664a9d801e02fa518c5db0bba124c2378059172d24be6718581125d275e2ee858313ad279e2ef8ccc93cb176c2ec8c9493c3470422a49d989c211524e7c10b0d461884019812d131f415436649358bb2263c10a821d0bba16f42dd89e713b2273c3b9814f03e607d404e80bb07ae101c49a89cb0a3608f406990ce931f263c2df85cb13c927766388cbe93b7035488a426f807a09ba4e4c23313b6179a497c9dd199a27245db892f199a27742ed8ce30bbe33ac2ea894f0bb6177428d8aff014228c2497c9dd125e089c2ed82150bba33344f0810700de338c237847f1965278608084f5172e123c64f49dd8bb62a7428f8ccc92f3134466649758bb617744ee89750a1e25e24eec5db0bba146c2938b5293b7420434a49d18a52144c5ae49c9939213dc67549c98bbe338a497c5db0bba27444db892f13ba1464666492f8bb617744e885d913b6333428d892f13c20b2c2de89c9047e0fd45fc4cb1847e1dec39285bd07e2471487c873c994f16346718b910936332264ec1170a8532562278ffc991b0d4c16f4c89807a40b25d5c31f04c52e8e5d59053174532163149110990718a41a0911098e317642ee8c698ca6131262fc05908dd30d63b6874098131b840ab8775071210c440287b3107221dc0c2856f09121c3a5fdc733037a0f4a5fcc76f0e4a43ea4c9c0632175263e4c9898e97eb1df438f4beb82161a8c185812d200a0b825f4c20d217124ce2c88932868f020c26d834697a717d429b4b8b855a2e2a5dcc7ab0f2d2ebe3ac85ae975b10cc2054ba586360ab41324b9f863a070c7d94b9b8caa19b25ccc2b722e52e2e18c81c317f20992264c65309912e1e0d985b696f70d7414447879f3e1e1a5bcc6f9232d2dd601b826484f309e413247d9a0fe1152105c20b054b0a9416ecce1091a331a152c4910916332a135c623006e098a105c26b00da0a2c6268ba91796082c1aa8c6305ba042c18387b9054a32823dcc421083e0ce420542dd989a0a2c5e5820b06aa318c1838c7505ba203461d82a7237d0b766268bcb02160c1c01987d304ce04b40b88423083e0e941d586db069d082e085830700661f646508c95041631d416e87b904b90b7608587cb0fa61f9c13382df025e1aa40e38c910a8e3262105c033060e042c3ec8ca10516082c211880d1876475c13187cb0fa61f9c13382dd025a0a3c0bd8ac50672318a3ecc6210d46098c16f82798fce1f2a105c20b0f96098c2f785eb05be1f6413c420b8fae1f9c10542a5806618841528262962708c489542a58842107c15287d290ff043c35485369083108420f8ac715920f744fe47b9854e203461d47af8c4a13c43c8c6530cd91a7e1ef8ac8896f202c43f426b84d6) (ReplayFast.packedGroup 6 0x18dc31884af02f21fac5be89bf999e3074362c05716f512be31b86350ec21d4c3ad87170f361c0400182531702124425785531462159c51b86c48fd718d431b875b0f361c042f585f30d9621ac3f3863102f22df46678c1d18a240d40858c8c8eb718d431b875b173a152c5db475b93be18d431b85eb0be618c45db862b0eb62ef45a9898f16c605c44df8a77021a00cc0bc8b7d199e307481a835306ba0e6462882df170a1fac133812f0382104a5dec75b176e2ef431b8635178312745be4bbd93be18d431b85f30c62333c60e903500ae2dec1a9826d18a2263c08782df0fd6099c5b18b17806604b23adcbb713be18d431b85eb067a0cfc19c898f0eb600cc0868b17170b00cc0b8817916fa333c01f8c1d18f2015c5c5807302022e024efc6370c6a2ef45ce8b8d13be25e44c7825300062e0450385eb0be612442578a310d8a155c3cd8b8510d621c441787d504c6000429b85970aa6159a5dec9df04a618dc31a8a070a9a2ede24884ae974731448298c0e93bf088c10a8125033618d431b8a07171a05ec3b087530e3e1c1c2ed89de973b176c2ee8c2520a632aa5cbc03900f12e162f585f30b852df62ed85dd170a414c5be4b938d7e18d431b87530ec21c5c8e98a06971b176c2ee8c6720a6304a5c0c5db0bba2e8a4c7c5db0bba263a5bbc4f50cd52dd604682a08a931ac43a987610a912dbe0f48974937f176c2c18591137d2d8e2ab825296bf064c08090449663189c6634a3f8bb2177404784cc946317642ee84eb098d275e242847b192d273617883d48f271e4c51f497980062cc48328b9c8007000c0278c7109d2110c4bc8a31191d25e62ec85dd0ca61334003902d1f3e30142ef8c0092530aac0e480ae902b005c0a847938b7e2dba027c44300062bfc63884e9009e0aa44e645498e3e4052027c00318e213a42218a31191e176400185dd0ca6133403f8c71005e110c30e804f044f1e643e98260809f133c017852b0159008e08a81508007013c0018553044e152401780228a932cc42a48b630f26110a408c19300e515262aa82ad05522d8c221855316be275c4bc881110aa20543ea84430a9224a40f6897588660cdc2094929892231fa2a4c4430aa62d7c2a487530ec21c645ba892918f625d4630492983da10444948a77062a0c2461b83b918952dd617b872096c7110c2a98b5f0a92324c5988bf1055a31dc0f685551946325c350870116c61b2c43887d50e412d8e17b8315082610cc6324b5f8c3a186c30c8bf12002328a011c023006240b45f842278006089c0274b598caa0a8a113c2270aa6110c5188bf11663011c8164a318922123466449d796ba115426e8cb6931f18dc31a8be720a62fca4bac6a1062a170a113c5550aa6110c30e802f04c21f4c40987530ec21c5c113492d847e1dec2188fe12095089e2ed8a5114ae160c64b8b5d1975013e0278443090a2f6a027cbd1000602741138223042a2f3c0278bcd199e2ddc2798bdb03322f5408380ed09aa24b42c28974809f013c22140038006094a3adc5db0bba18dc31a8bc120a62f3a129c44317b612742428b77199e2f3a001c0030eb6094c4c789d70a9a110c3a987610e2e28c451bc54d146e165c24e8485171a333c6554a378bb617642c08b68946317642ee8cd30b2e2d8c2898cc893af000c22189d70e02110c6538ccf195a120466449d78b1a339a494c9290e061c04636492999ce1c1c63946c58bb6177431b8635183e414c65244e18a36034c11e90e101e912be2ed85dd0c6e18d460d9053190d094e3ad800308861d4c2ed87610bba1c5c2708c8b1946325c38086c504a612bc2cb8c93090a20d4643860508d912be60d8c970446176c3b085d916d224a42ac85851ffa278c627837303262cc41aa8c6484a7328c64b87010c3211142ed85d90bba414c643863513ae165c649844f1ffa20d462784af0d3a17f412985f710d61b2c17b830921422fc24ebc2230bb61d842ec8b69125215642c28ffd106a278c302819306de40d2362c443192e12745c044e18ec2000c3a987170eb6110c30d803113b220543ea89d709c21c0c3808c6d194e1b1460087210612330462a46c580763e8a270c6c509c1281e2ed85dd1852414c65649d7888625e62488ce6904300ec0c9880f80ae01e2362c61b0be618dc31a879b0ab200c42ed85d90bba113c7fe89d91022215436286cb0e6e203c8298c7918a2320c1848bf2901f305c6078c8306122f9a3cdc5db0bba30cc8298cb489c31384018861b088202742ed85d90f36330c67389d9101e3e9c4108559089e3ff462e82530bee12bc27c8b58895f176c2ee84af16be16fc2c28a370286275a41ac5db0bb23272410c5db0bb217d434e8347193a336a3cdc0310c36276440888550f3615623f6c11505e51e6e30d85db0bb2113c7fe81170a861a742fe86cb05ee44443c98309092231523c9c49118011d6e2218cdf093a12145c98ccf195d159e2ed85dd0c6e18d46169053195d094632a8666815720843cd80aa800702742218215043a000c5ef8bd103e6136c04182510eb61e4c2a58bcd0c3600c44ec880f102a1e6c05781c90ace2f223c9cbdf013a085410e81f317ae165c2ec8a0716151d6e04184db05ee1e4c41787ed177a1874017875b0fa61e6440980af08aa07245e68bc90a960cb45eb87dd17891fb636d8343067a)) (q (ReplayFast.packedGroup 6 0x28c25e7c5d323012f3611890be979308cc8814bc78ba642ca422c24d10892f163bd842a9787037480446358c6a18dc7344bc18902123471b4bbd892e12047214bb784b609645d9c40b1747104c5cec1b107a92e4e02284eb21252e362ce84ca97171be48ac4b858b96402a5bec5d116f92e06371835896fb14e45b14b7b9eb63dbc2cb8f6c96c706cc2d94b5f9ea23d3c2cb8f4692f714ac289897a96bb01842374b53842e083c0f9497d8a5614a4289897c962f18e42384b1580ba08a24b9c51f0a56144c4b949778a5614a428f8976947f28fc6e183011b7128fe18c83031c2128ce12180d9045111f658a8a3308fa122451f4a33962a28cc6a084811a892c5658b847d162a28fa58bca331a7d2c5623e849b1e4d28fe51f8f3888fb123c23e4aff88f612347204acd959a0c1c18f8eb8959b37bc1848dc088fb125423e8f4c947f126c2418f2a946728cc6a9847b1a8d28ce24684771a9528c68008c22940f087410d89e58d6a0bca457c5bf0bc922b645688af0c2909be2c1826e93c7161449349df8d021852439c77b10e527663b5869293af034c28e86730a011766123886d236617648a649c3848602ec0d049bf848a10f24c7c6db0e3925e61d0819a926b08cc0e64875847a146c8d5426f8ee6463a10ac85310163f72027c6a305bd000e0278215043a176443a854b126a09bc5d98cd3000604942a881f319be07144bc898f18e232ea4c7c59709b628b24bcc00319be07146648a3309d232ea49ac87509ea46f243ac9d7009d21ae19382f090cb0e5c0cd48598d5e150a41bc61d021a472a41ac6b10dbd1fae316834304d11e6e31282508ec320dc43a46078626098a2eec625202a159e30586668a930ce442c43478b2e2f4c1a3426f890a013a111c017001202fa075c62d0525013e5038bc1199e32a402785491701013e3cd8003024a027466780eb183a013c63c856717e6015c13786090c0e181430185f90446085410e8761202a19b43f585dd0552310415b886505060ee41b783990826204e2ea81f28fd7085410e8307062624d45c6835d08660bc4209801722fd17762ee851315991e6e66780eb183a013c63c856717e6015c13786030bf2088c3b08339065a0dbc14182b718820aa433382c90ea714ac4a1456786863e92027cccf04de17e42a48b81009e0a4c5f9404f84de181430e804e8a93333c60e825380ae1b12027c04f04a61102263c5f90c06199a220c0331715094e2ed85d9021204342a18b9c82f307a48a240eb84de181c3cd8179199e03aa0bcc5db0bb21a843518b9d1ffa24d2075c4c717e6093460e879b0c3209bc302860302f21524220800304a62e0441a8a3f173a329422385f70c9a03ac6204441898e2fcc3cd861900660c7c2208b8d0e062c52220cc1d00ae1e6c2638bf30a921f9c18f85670506186413786030bf205e415b8c410882321c5038c2f10e21f543a982a91702131627a866c888300cc12685d90bba11042fb864d194a28fc2628b81099e0aa422a90e51089152630c886b0a920c7c3f5454990d6307430c826f0c0a094c2a488210b862e323a9c24d183a18641378605108a094c12f854986120c5449a8b8d06ba3e0a263c26f0bf20a4e01e8f9a84df336460e8057052624d44f289bf173a2e342638bf312f200f4137879b062e1c0c2a49013190d1526350810d0c3600d4365886f00f2099c7e144c7852624d44df8b8d098e0bdc18a8548898f0a4c49a89bf171a187412689e5173a111c66c81790ea61d844f18c41098e321c4098b811462329432689c304a6155c3cd87190e061a8453b85f706561f2c63c82a704bd204e1498935137e2e3430e89e5173a013c017898e898f187466c803704c61f4c40984c717022d744ec8ca51f3e32ba263c0370c3a33642ec85dd08aa133c26389de93c70a4c49a861d19b2307402b82571386000c1298b810076045404680210892321c01b82630fa6204c22a8aff13bf32942688ca893870a4c49a89e5173a26fc5c680330c3a263e13187d304ce281c257c10d13850a4e66c8c1d00ae088c3b082d705260dbc144429399b2307481a90c5095e0a4c5f989df0f360c2c4ef879b0c32263a4efc33d1f49263e60e86a30ace1f9c43587eb985e281a149c4af0c3a0c1c1588c1d00ae0adc620829317021b1601c85f5820201da149c0330552020413287cb0fb61f9c14985f50acd12be60e800304a62d7c5c041798c6218dc31a89df16fa336460e86c504a605e449a84af10422e320bcc6310c6e18d44ef8b7d02f20bdc4df8b8d0fd615262a4879a8d8b18dc31a89df16fa05e417b8631183a1b144c790a11f4a17f43cd831706162e344f189348d8b0c1c18989350d8a2e3251bc5430abd12be0bc82fb05fa12ba4efc49d13bd278e60e835d05e200445bd49df8c6a18dc50349358bb617745d147eb82f20c5418b84ae82f318d431b8179140d1d6e01f880e8bd70cf4136456786a60d74628810b05bd05e60bc8bb6895f25e44c7417982f218d431b875b0f361c045c987610ea61c5c25782530292154c2b344af82f218d431b875b0f361c045c987610ea61c5c4ef8631024a12bc2f585450acf17644f189350acd17ae111821503320e4c6679035183912be0bc86350c6e1d6c3cd87010bd617cc365886f04ce2e740868b17025a263c016862f1fbe2e020bcc9df0c6a) (ReplayFast.packedGroup 6 0x1dbc1ef8729216a4212848c51312cd25ae05185c9212112de25b8c92927b053c84a48918ed21644448493b927624f41f5896aa4130e1c2c88cc4a40f0f8c1f28a2a839b0ff40e6493b87be0fdc49d5205863237ba8fecee70e023ba28fdcee323e33d8c3818f609d37372474d83071c31479e11f85e8a3af215c39c5111828240c27fec2e322220f42616c23d0ee614ac6164a378b9e28da760cd190906390a72fc1170ab126366d084891b5d262e4c6837f131537de2e58ffc90f737dc72f83071d81128e43d84a2a3a700dc0198de6a3833ae41808e54a36338b475383091e2d0d5e0aa8356a32f1ac4178519581ba141a7a4c53d0af535267a49195093612046a451959aaa120c7a94f499a9e3d242448f60a31f08fc11982391319335666a8e5aa31328542de8a16a303353c79a84951ec145665c59190a29b18e42364b358bf24532513cb4f144e0fac59a474395b21d0a1ecc3d907de0fc451148a98d6222a28a6c5fb0d154526045808904512536289894ca27701742384cef8dc21184677856ea2571964150511d94de143c5364aad8b022ab288cc09504512dae2c6858116d540967c79025004144560ea80c6a223085c1b751038ab6158c35786dea1f7001400780c6915322a42af50f9921a143c48850f7892a33fa874c7031ee1439e2e785aea1c71da42c885c70bc943868808f872109437e0078470839b1c942e281a7039939362df81a71c99436e32c829e839717240e54b638ba22d8a64bc1550dc6325a867c51308c217a48b090da92bb14ac4ae450181aa144c2805025826a065a3e0c6050c161a2a0e6c1cd0f82409285fc38314ed42ee1b7836d02d20a1a5f9c3cf17e60f42662c76d0252172c662453b8a7615ea85cc6e1083114fe29f84b90b5d42ce3278666a12f02ec84ac5d503f1424e12b825b06d9331611685e5109621243d98ff3198a06024efc68513bd417682e817ea1132b6430a4b638a7e2d8a83fc57b0aee05ac2384ad9889e112c2bb48f9a3b22b62454c25b089e1aec30a48a7914e22a430a48f791ee23e430a507385ca0dba82fc161073640aa82ac31d1cb941161858e10960b16342c08b04a06f191c52a47438cde15f2388c53b20351c3638887430e19407e0d981f2a017058c8b4495d8a262572804c091054140167b08f3508f63d22280c15b0a01400e39281a70e7a21463e081cc90331da41fa823710322142800c157196d1f1688081a50ff21f121d9c727076521461fa838910a13ff689d90848a03118437385009fdb1da48c483f10d86206257ac51f0a262bd276bcee71dae11ec7684fe58ea21d7c6634fe387720a7a7efc7730bd13f161718fba9f873a5424a8e889f4705b41b9493582520ff45e485cb109621243d98ff302fe080c49a4fa1a27630d27cfc15b0ad93e663a8875f0e2d3dde1cc8718959b2b3472a8db70616383a7b6c85718693d3e02c850699cf11dc71e48878a52339a414c529110d140641485009cd32bfc72947b18f620612443c239110d38de3618f1695ff2bfc71c4d4b82aa2e025e2c77b1fc62f126a3c6e10add34fe3bb85e89a171ddc2f04ce78c8e339a677c2070a01327e80f8c9e99db345c71c84951ca533ae2c6851318e5339e2c6888688ab00dc22a4ce38dc60e0438748878eee425a40cc8871005129640c84a499bf05b41b84cdb90ee1c2228bc517164533662c791a499af164463c4cd59be60c1c75e4c9b823a326a669c231199b0fdc4284cc78dae1c5a41fc83f100532762ea90b0844f00bc1138c1483ff069c8a4905883a732742da41d187720d320c3c1d103fa074a0c1c18703fe060a662c20303991d062e58bc920e61d023ddc76d0f75330e1dc840e99832a5c1bf8a80997f1dd465b4cbd80be0a2265dc3a300f532de11b90de977b393c5de8e5a98ef022c63b4cb591120dca659c39b00f132be19a8d0099571dcc6164ca7837a0f52652c063050d2d162898b449947346424d8e5a993f35547bb8d42993b06f40d9841099370eec1794c978f661fc443b8b8103020c2c3854c938ed21b0c3854c8f85423236003800f00f130f611b858f0a2630f2645c773047216442f44a9d800a2a72643ce5505fe383a63fc383149526de2c189b698f70e1c5224c79937216145824c7783b602fa61bc041186d31ce11f8c3c98e3022c0ed80c698cf001c7f24c6586fe26ba62ecc5d149d21ee87b85e89033206443d4c61877e0a8a62ec46114a1316e1c08a4698b307bc2b14c55a0be17a2628c11505e1313e0f780c4989700ac0a84c47a12a21ea620d04b1fc22f1261ec77b221a2f1261bc1e902a2005c05f4c338236150a617c14906a130b62c68fa10bd130a64ca858514a13096371870e95cf342c2f44add95ba0fc41ec8ae695bb2b741f28af2984702340614c1f95fa2b7c1ef8ae8983b04641784c1b87a646140dc80c6982f090c0f84c1380b211c2607cab907ea2a5a604ca9b07fe27c2602c10b009d300652c89e907ee292a5fec00f05412fce04a82a097e308d487145c38c32170a494c08112512f9e2c38c0897c716f48ca47458a2e1d124e9c03313a52f7e2c7911c8e831dac3a04bdb841e3f125ebc3e921112f5629590e88f770f943dd4a07823a281a457c233115d181e019860697a718943334b9f805a2e7a5e8c0d522311ca60d5872894631754873433b8676)))) (q (q (q (ReplayFast.packedGroup 6 0x313252fc421084a297c969909f084a107c16c8a6114b6290c19a83db18e94b4e211842514b9427e1458423084a318c5bf8c4d06aa29725bfc28b0842108c900806d082a0a446488c0d19422f2c223810d005a0c5c84f8c8916fd427e127805102ee427a968c42108460c9417652cf9752031c10549b9884e26e2966c16108461d9c863837307260f2450352cb9912041a7d0c76d1f414b263138fe6a58f06dc0914b81935227dc0948a748fdf0dec16c87270ed21b0c3f788850e751fbe3f787f717014b162e5823322a94b0e3768576a5831b5c3688614a57f0d1419c819aa57b0cb47dd52a983764aa295dc163257309040cc488d911a1cea95bc5390b614a9e28292a71f514ad6300866ca5670e644df52b1837a1ccc1e852af8746092421e488d911a202c7c252ad8d0a119c2855297889a189494b52aba4e61abc35582210af54aa60db8020a1cf12fc87352a78432140c2db52a584860682951c6530995450e28285070eb2450a950c0bb09f143660de90d88e571cac3978614a53f19f47d4529d8c421cdc18d86cca537037428552998ca2194c2d752978ca6185294ac6990ecd4a4e3be9262a523016403c528f807e41ca063c041018d4a36278808f01854a2e15882d0807b00f403c5289832601e2943c089011e3ea208bc11700414a16376901a818f07a406342df8d520b7a941c06f20554a063bb85e6a08319f48209172978b08fc5e24c0ba1b6302c7d4527f88461bbc3b3527980c649e293ec6ed0e3149ee4a2806b133149e63208470a4ef1bd42be51678782459a8e6c621239949d635b86b30ecd15fe37887670d6e15fa7c3cf87076d49ce35686ab0ecd49c611783ff0142073a29fc72b0a7d08ee11d8c6d87ea3e1215ac0d5056931ae6368c6b04511de63bc823f0a524872937c6eb0dd21852936c45f22f949ae3bf839f24c149a6339851d0d25429e11d90a6a4cf1b842c5870ea4cb0e6c86352638dda1c5a853d0a701e9351e0ab858b1a8d498620389be8e131ddc930468f8ee214bc930884b109a21dc42d868f0e11498611e852f0bd1497e1c48fdca4bb2e8453b4e9f9d3e3bc41848e20a4b71bb42be5185880a46120a5c14b017a07e292cc46d229a495e31e8766a4ab40640f946958b0e1a52929c13f026610940718229035e43d2677c64714e9311e12b82c290b3158c42c855a80bb0174237486184763e12416c6470cea311c8dd46958ce61dc4323869510c2219c41c882d19dd494630685ff0ccd42ae8558504a49f191c387520b828607d28bbc07700a60164285510d84b605740b0920aa1e30a8c16150ab88e601747d4469f958e1a7c569507380b201da65ac22f07fe02840ff47f98ca2199a3f1c407073a26fa159c16d17163ebc6528cb482631dd411f8fdd0b1a4432095c3db051e1de433a812b05660804102917682571f8c3f087f910020edc0fe90aa8007000c221400182620004095505d849a01443c6c78d04b927263bb89c89db70f7c4f74a8793e22a6c1f58a869daf091c0a091b503e1264676b89911daa11dc76d453b8de214ea7a6c6f320e5352e1c08d4a96c71cac5b147118de21c4266fc6f919bd32963208ca4979f1cbc5e74f27a2a243c266bc6890cfa0b3a63cc1490ac526de63c8cd7136d31963b985e495c708e482e49e3805e3192458c009002201e2456c8ad13c622c2456c5910b0622b2502cae915c6281223cc4791e4e121479c4479892211e47a64b558a52147c2898b54a49b002c0098078962f016458b524b831a08a2924c4790922122c7a652479b4e3d5426c8f34a48b393c6d38e9124463d826cbce331b2e0aa4742524388ee1234783508d830a4234214463b80ae18ea2d4c0970b5206fa91cc2a91cfd35d691c8a549ac7358c15382ad1ae9031e04784f1018d49064ca859114ad420e11c88698eee420c349443190d210c291fc149033948f65258a5706fe291a91dca4b132a0e2452b52398a32293a91bcee31a5e126c777523593ee0fcc52a523390d242aa840c23f046627c26fecc7314952f9e11b8be690d321a48404be5810e2f926b1cdfd0556358a918cd931c5e0aa47404cf5854e33d2687c2ab1a1d48be7c79046a45b187c731522b914a161446c522993422a8c1c48a908c7718ec14352278c760afc14346cd8d421b32912ccc1156d2ab62c68aaca43740f452551f99da234b424a8ee69f8716342c789aa9a4f3f0c6908d27091a348a7e1cfc322c3126c90d4d33a2c234f4699848d1a6d45868b0849b092a3be28b0ceff091e3c52767cf8f033d319604082a923f123e647c89b289ff458427f49b991f231944dc49919dae12342408ece9317262c4c8508f8eee08e48474ae387ba0fcc56f4a1f87ce2cca504cae314120f6c50f498b8712262a5a2c5291689488e30e822688631de421852218afa4642840c7790d251a468408690a43f08dc0bf521da21a3f7290dc48f1d1948663bb908ea42f08fc7f0c77b0bd23f848524ae387e60f745715215816602e47c842278552089a909c49b19fd48461548e58a41f083c10f81068e5304842af45c18b821ca2428c727034a214250cc725034e17142cc485190a21cfa4c8ca1906fa2642844c711211148362e385e695cf1dcc2c18ae704dd25c649d8970a4170bc43088f8ea16b085c10f809b1f1d2e065c08203076925ae11e896a8e53) (ReplayFast.packedGroup 6 0x28265048a26965b04847d74b2b8dda3d22594c75f0ea21c7a261c0e109852c4e29389689623396c3818e5c91db1dfc4764afd956e0e1c53a4adb8482494c0cd40df884a037c04b822895ab19741e8459d8bae16742af4ac789e230aa056c08301592b1671287011c4d1abe35792968987130c7d44a1189da3f9a3d8c58b02ae1ec46a3498b81ba4a7a438c6ed0af5210611985bf0bcd1d5611e8fde8e63058465e469d928601ac4ca465f8df23e8a2c3c73107a9105604c865f05411026184831b063e36fa1a0c341060e0c6475743419bc60c046e343338dde499216ec6e10b0e493a0e7c1a507d6073a0ffc5c503fd09de3bf92ae81030a740708c0a809f107c0408c7d009e1084205408185ba01b4109821b07ae02045ec827706820ccc0e3855119b90d062a881f486670ccc0278421083e284450983db10810cce13b808117b20c641818bff082a314a148d1e507b2481c50d427781022f64672831d08122ffc019862104ee098c3e98267009e0b740368421083e203462282a705221cdc66e854519a23ecc1fb83eb16310a460278ad284ef02045ec83d7009e1084109821b083e47a45d8408185ba01b42a98421009e108c8ad8c530102339418283d70426086c20f8cdd0e6e2c6c58f83b107ba311450b880d03ed020616e855700d9013e17b804f18a6480c668808119ba09dc63e869d17b20a441998bff19ca4a7431088710faa0d0412f469d8102013c6299203024a1a745ff84150ab91a760278c53240633440408cdd04ee31f40e3810d05ee00cc09787ab0fa20d048df4277809e314c9018081065a0cac2ae4081809e314c11082250eaa084c10d84230ec6107c13b808118fa0cac1908ac481032b1c56a83d704ee33940278c532406334416e806d044208943aa82130436108c3b1841f1762154c5ec81f1021a00b40e18b9f0f4a1eac3e8811717fe0c8c8fb8c6b0e36066c622898b0556020434e4ad595b61084211841f15aa2ca41f48ad695ab108421183df07ea2b5256dc4210846107c5968b2b07b62b6a027c04f17fe102616e901300d909de16e855100d9013e13b804f18fa0d0421083b114910d061538276809f0d045ff821304360884112804f066e31ac1a2840923ee311416e806d05522cc45d844098ec61d5438d8423083e0524204404f85ba01b4313804f088a32e456fc4e90f21013e5638bb106822ffc8fb8c450552020416e806d0c4e2f64085803305ee0a2c82e8b8f007e2b7c19c8ce5108a18843e5804f0c9a32e4274845c95bf0b5c11082250426086c211841f18d6066c1a686db08112b1e16e8b3100d90d0611082250eaa084c10d84230ec6107c1a18341066a2b16635819b0e36218a560c4ed0cd909de8fb8c44809f1f9c12786a3021617dc3c28277009d2afe6d084771b39000e0019272957b176c88d4a7b8d6a0bd252fc563171a157a0dbc1b70a8216c2507c2bd050d08061dd82f4822f18845d240f78076045a078c0f1040203da4ffc76f034e171458942e58de60dc41b982e5075926e62f3912d0b3525ae293896a935f1dac84247ef850a0a0c3018bfc8d2314bc348900687cb0f943f748f98efe4aca478c29d01224462476c39911d31bbc38f47cf8b1e17a216fc10f05bd1ea630e825e8c771d7c31d83708f1b3bfc77c84811ded1e1e30792b48d2f1ea427c462f8c5e2bf41ef8ade8c5f0fd41ed8b3a881326e447c433b8c3648b2197c02f04ca1f3c05442db8c1a17fc33242d984b2311a13dcb8b194a337a13ac6ef06dd09ce89281f08097012c317845c84bb1e1c13d406d865e2fbc211869704ea09740368c0d005e0b645e58273189a306418f8a5f158909ce1458423060e0cec1398ac485b30cbc5f7806d005e303413a825d0d2e0a2c210842322b6313419d8a4704e7093c16d82d904e623a43c6433b8846109455e82d9157d01b613a825d0d2e0cbc210841f175201b4105880d189a30ec1d891f318e909d634b832f0eba086c2118425067629ec63a8ba9041607a4406840918760a3c50792cf23ea32642da85bf162109762118a4704ba313434b832f17de0a2c16d835518c609d463a833706722f2c1058ca10066303442287cb118e0a2c127842511d91a76145824f084a107c4788ac304e61e1213ad2d50d2d097617b8697065e2fbc145824f0842108c212841f240201b4648802f088e2b045e58325065630c41998c6318ea1a743058ca1053e188412e8c3b0f961f4442a89af13fe09d456149ff87be0dfc36349af85ee108c20f8ad707ba0f7c4ff86c7028247644d74ac188460bdc5238a5f884610849008c91088e0cbc5f7828b00da00bc606810d049e109412e87cb11db1e141398a428d2f0cbc5f7828b049e1084211842514be2dfc5e5820b0066303453d8ac111da09cc34b82f704ba1f2c3c2810b021a31349008c908d2f0cbc5bf820b14f62f2c5f78421158e0c1c34b4b7f94be108452484098516108420f833b14f631d45d4806d03d231342048355066e318a53dc32f17de02748fb8b8294bf108c2108a7a86770cbc5f782a725a50cbe1978c4d05160cec631835514be10842118a7b148e0a3c969433ba0ca0cbc626833b17962dfc19a8c750426086c5d481f10386427c96ac3b125a747dc61d509f884227ba5bfc425083e0b3468080431fed0cbe5bf832f18c5297e84f8a5f065e)) (q (ReplayFast.packedGroup 6 0x9963b69002843b08743b3425f806e188c26b87d90fb907b61a28412825b1bbc1b6401ba0a2006a043c1b10799008e8028477091a3d4a00dc01b08961124349844908963d4c2469004803f106c20b838a8037112471d8569003e008c7a1801b060e15546f3401b8892008c7a1801f1c7615a42aa844f08923cf4087824d0952005400691d31bce006c3d2812d02e201e200dc44f08923cf408786a9089a3cbc2258f290036183421f87e7105e0b8429a83af08ca1e1404382a31d15008e22784491e7a007c71d844d1e5e112c794843f0c420c241328de700463b4c12f844f08923cf435487d110aa170c7a04023895200540069288803f112471d844f1e7a1134797844b1e5215a421f8eb3003e3d0c1328de709620bdc18d83151df607b401144b1889210fc2258f29089a3cbc2278f3d1c763acc00f8f4304ca379c475844f08923cf435084a9002a00341928ed30962473401785f51b3912c622487031e8109963508621049a00cc422810d0f961f5441785350a6e118c23287c709621e1200fc4491c7615a42aa91d31bce007c17b832d0b32112477d844f1e7a04342548015001a11041328d9d0fa6099c6084599889218747a0401f889215a42aa8de71c7612a4308801f002a17fc00682f1106a23ac1898cb31da515a6224844b0ad238ec72184771c9d15a62548015001a01e42b485990c2217fc224844d089e17847978f3d0b2e237c2ac855b0b5e052480e86de8bc31784224844b0d2711dc80245e18892112c2268f471e52135c311803713c116662548449089e064c2ad45698892112c79f8f5108ee3d7a288c31b063237d21eccc6307b114367da85ae89cb1db47264023895211240068ed31d66379c0c98022895311242258c9e881b1d5c3a6871a85b716e42e585bd112d035606a892081e708f407940d58eda035445d840d0a2223ec20e850d05b612a465c89170b7a1394479891d15b2244c34987391116213c3ff85e70bc207f42b485988d27144447d841d081a143416d84a901aa22ec65c89170b7a1394479891d15b2244c224844f0d7e15840928143029e22ac47f823919c20c4484544e58eda112422787c9110a1ce435f855889531a4c25442db89520b6c48d80d5117611242268e611222146c45080bb0baa13e2254c2db123612a473090f88953243416d891b01aa22ec2548cb9122e11347308f57122112a648685c705b6246c28888fb0ed21eec04e8e6112222f442548827104613923ddc449089a385c923476981aa22ec2e889168d27035477b42db85b616e43b487bb0a2223ec33a8693210622aa349c2db0b721da43dd851111f619d43b680d511761034349885f10ae1ce40a186bf205d0b6e34680d5117632e448b85bd0ed2112422692a105b51eee225844d0a3233d23b4c51111f619d44508419847a14bc434440d889a113c3938da081ab143406a891d0ed223cc28888fb083a113422782330b9610342f28847109e1d2c20c8da08a1b144447d844b089a19c433b8505122110362c185911226371c45540d581aa1db420689171c2e2b64489851111f61074726815702b622ac48086ef209e499206ac51111f6112c22680d101aa33d4450440d9b7e1124225844d089e43642e785af22a21d6410c850d1222103436d8558881b24141f585cb0382112c22688ff081a1eec78284fd1e1936fe16d844b089a3334119876d121a173428888fb089a113c48890f90bce211c424882510ae2f4448b90d91b7e2412730c44b089a333267ad1951221144692882c90a2110262e88cb8868310241a04cf386ca0a22451c20d0879225e44b8cb91145144667985108cd313e43344cf3858e4942672ccf719ea33ca66ece611c260bfc7114b798ce648620e7c0a3039d23ce225844f0dc61b844808b7912251446288876d124114464508cdd12223bfc486851119ca16e411e88f31d5e179a479c8a11dfe243405288f29dff3bfc672c8a119ba244428d8ce49d5f21343cf912699cb08f4224844f11e624843b68ce51092215c75788bb1972245c2de872520b21ce41fd86bf11fe053c2b04eaf8b963aba672cbc92356339277fccdd1222228428d85b911e624847578ef78baa22ea757c23d0eda179c4248ff3089a113c1ff9271196a467c0d189170e4616da70bc44f0b1a163c2c0891d11564a144894dc78896113c6e1c1630af12b663768ad89b7f0fac8424cdd8d1233726d0c9050e4a436448b4ce5922e32e445d474588c2435c2c0874499bb112c22680e70a19334610b820f03e9333633e8504997306cc8a84ca181ce3eb264cc31b1c2104e60d6813903e93246122840703e931f61cd913298eb149443441d183a20d42635c241230d318e1fb829087b30a441ec91ee98a7090480f4c4d9dd239541868f1692f3058c4bc4c47988e0c6c1a04c47988e36ec1828db0988f0c0c18e8e16988b163c4cc4c3b89da3ea2618c161072e30ae606837098330b8c1d64c0d8c7a1be421644a38eee191c2c684a298170f7c8424bff8c7a1bb42164bfd8b3e1cd25f7c5a70ac12f6633e8b1697970e0c1bc8a7c9763172c66683f71eda200a5d4c64f0ca21d9a5d2c59102aa0e048c94b9f909620e46a34b8f870e29aa5c6c3fd24112e0e6d791751d312dfe6fa8db90612370a59dc315061a3c7a560c653144e18943578ac10ab5289e52f84ed0ac5) (ReplayFast.packedGroup 6 0x45e01781168677188c19d46078c3a181a450c15f2505227e27492c88d0313dc627453f8b9e14fa261c6810985227608a92d081c7003415882d901c5226e51b856290a30fac42848918eda37da43ac605115121861bd8c96905308cc49a47ff8b9e3c9a2e1c5810b851fee1fe8cc48fcb163c41447c797822bfa3dfc389197d1d061ff87408c1f14ac5f8459b845a2242204c75706e50ede274898a85c303747d442db84b6095c0aa815711a2197c46c41fd8eee0b6a0d5c59119160e043e3884a834b4a2c16c412b85b20ac417082cd034a04ac20488e5118a0b8416c81fd076e0a3c0d588e6876f172c45b41fd8b9622e20d5c8e5034a04ac4798787081222fc46282d9214a20043f087f713b6426448391011179069609585b9117e239446282e105b2069414787270f0e06ac41581a3076e1fdc46a8801085d06ae16c82e1117506963c382d905c2102409585b9056222740d9882b059904ae3c388c503fa0b8420481a5120604ac45f88e504aa06ac71882a91b2a3c8427a8f13091a3bf20fec2e108120694481812b117e239412c8e830f0e06ae2e98909047e2fe20d2c8bf118a0b6412c828f1d061e1c2798e7d1cfe1234742412b881222fc47288c505c20b6409588b9116e0a3c393876f181607f487e412b8256102445f88e5118a0b8416c81ab12060a3c0d291010ffa1fec3fb87bf0fca221493889af113e24642cd88f68357231416c88e5179a20043f088030fbe1fdc88081ab10ae20243df860f117e239461a86bf0812231412a8e3111420aa446d88fc8c1f04ac2e787868b3703748338786835704ac20488bf118a0b64300860f13b6241c15786670f0e426444d412b85c2231447288bf081221d416c88b9118222dc392828f22f606ac09587fd0ff61fdc46187ff0fca20042cd89db10c2129c4c588bc90eb102445f88e5118a0b8416c8875122a24243b790e090eb102445f88e5118a0b8416c8725034e21d4481828f22021ff43fd87f70f7e1ffc3f2888524e2166c4d7889f094e24644c588f793b6243a43ac8bf10ea2392479c5cb11ed102647988e504b609641e683cf0e4606c422588bf081243f411888b488131dbc852880310ae102447bc5bd118123ce17088d4917f239446282e104b609641fa83ff117e021c45c48958b8a4592430c76f10c22f3444a48db84b609540c38c35024a4682464c2d911770ac416648b38366174485848ada5361a5a44ec90b0b7a242244bc241241521d61188bf885c31804307889705c117d6107843c8a37091489142e191ca17d444c86130c0201ac295851b114a09dc17088e30dbe38dc46645f591ca1db4005801300ee095400c825910ea17d405f8ce5113a229e2958898913b23cc69b489b916e028444e487585b2184c300860f0c12226c068823d0a5603d43cf884d0f9e4694453858d04ee23da2fac25b04b217d4005801300ee234c16c825907d20a3c68f451b84b6096446283ff07d2234c2fa88b485c3096c12a82e0825b184c12d86010c1e095c304865f025a0e4c1ca88ac825b096c12b865f0c26180430786091a7604b4456451982c6496a16cc8c905b2146447d851b1131146645982c911ae146447042d9919221d447f88990592036c16c88c511aa23843388759047e22ec46983db246522ee22588bb11b623741eb88b50b7e427247fc2c5113121d643a88c911aa0b1c473487590ea232447d80d311ce0ebc3bd842704ae096433f82c3118a086410883db213a470c2dc809d014222d40fb81f3029e102a43ac8c910ea0f5c45d88d290eb232447d90a51012213c469844b11ba21d447248fb9166235a479c25504b20aac1568dfe84771dbc11d48ef81a6429a475ce0f1c3e0bf46db48e78c02183c33348df829e07ca46dc25b04b22e7245fc8ef123e0fa448148bb84b609641e683cf04321d6416c48b381ce1a2416c48af8b7a43f2455c1b30d2d228e91c8d909143096c12a8f231c620c2475548978596199a39dc76b0e75217e12d825502920d32225c1bd0895211625c914a90831a0c161482d801a091c09f90f5236e02c408348278dda455c0b1824905960e8c7f8819b007641ca00dc01b0e3a1bbc1d247e78362102c0fc47dd8eae1d3c20088a307a11f662018bfa85d30ba41ea47d5801a040476b47c78dc605543d987f110ee06046a5870b024a468a3b0c3d1079a19745ba4677a4ce1d846a3460d9326303486345ff842208648af4501807e01da254c77b214d11366c88f13038a376a225c25b04b21ccc1ea44098b961cfa1b6c0e70746037416642db847a14bc88342158eee1ce206ac6770a01006e3be8716802b1dec10a400d8036239c006823f06da112c22683f51fc240f4295851305b6172c2de9195117e1024492400d8bfe00343068666801b0db400680d50596005403b84a88f771bbc1b847698eda17923a5c403137d15b62b6820320f907f60fe8f86842b08548f3473984723152349c51916f109be1ba826e80370db400d464d8ee622ba308c771105917d620180868bc308e487145c38cee433a2ccc37f026115a63c087e289af10148a744b18bca475c42442658b7e08cc132436d86da160446d444f87ee27fa224c24103e210fe10b819a882f125c795438b8eee1464339874b109e21021b6c58f1b8e2b642c688b285c305241ce8348852b020c154864d0529))) (q (q (ReplayFast.packedGroup 6 0x2b27ebc6ed20fd3ed62c68a768127025c049818e9f67393c7b183091d693eb618f8dda9f470c7c78f4f9f8d6a0bc246fc40b11be103a591c5130a522c8a7c8c65b09993e3e1e582a29f0f443c6df4bb98b5a13323a2ca7114de299c3a28944815f020c0e2802d015e2ee400043478e5616d2097c10d038a00b41a387a5025d3e060c7855c9eef1edc64a4f6d98661572260c9110042150c05989df0982026a7abc0fd045131d60a18c749ea32dfc18f83071d7d3d267a4831305f637027a4cdcd060e3a7227fca5b14de13fc53c4f47898216c27a1c1b91e7f06d4010494d8a5625322bac575226d3cf604b84ca9e5f3b440bd8de488f311e48024f2b946643ea27fc4ff17913c9e09f81331e4724440834f0d8486066460581ef241d3c16211816104512e8e5d183ce989f313c6454eff8486368277ec24701b608a2623c341188e36d277dd29b22ed3bde29489510a264a6c5534ed7872644422fac2e3080217d2767c53921cd3ace29c85cf23713abe14b8bfa9d0b058c0cd4e7f81c60b0a02fc05f00b608a273bc1050451312e01d8c4a9ce319f47d485092011398604a82289c9b1bbc7bb4e43848a06c420181f09c771d7c31e82e108e12c567c08a6723aa29da221c443162938de221913c8db3110c36c4639888618e2039c44300e5325e2218c9699c3110c6704c4b8886312a06fc44301bd2ea62218ba898d7110c635400d88860032478c44311e129ee2218a7a9c2f110c966457f888615fa4f2c44313c9382622191489bef110c93a4de7888649ca6e3c44324b136fe22190869b7b110c93f418f8886063a519c44314651ad622186b49b43110c8c3411b8886046a483c443120d363622191169ae7110c81f41e78886079a6b8c443206535be2218fd68057110c0154069888601a23b3c4430ecd08a622182289ac309045a9819a9867110c93a8c328e3724d438d4ccf8a1244e251ec443162a11c2516ca3d145933262798cad807e189c22e432f83860ab41974ca98baa19aa5c8c00521dd2c7658e85bd163d0d1e7d3882f068d28562e585bd14292e2601d81508acf17f42b3444388862e4424b8485093a2e246678ca89723332424d8481195a2e424fac5bd13e92b3e12882c288ab11545674d4b832601ea22ac5bd15a509ae22a90e504d524fe4a085bd127d351e32389f8995b333c6564cf584d6188c8728454896f08fc2c186e1096d32460a78c9096b72a942de8a9e945f003c03b4a2d96b628bc2de8a2c96b716fc2e58b5a810b00140424bef8b8e21ca2d1c5a317dd2f563b68bd493ff0ce495e47ff8dce3e7a3eec1b30ffe11644ff45f587221f747fe836f0e9a17d2670c69b2529334e33086630c2901ce003800f012a01cc0ca924a8db300e489e46d38db21b4c30a4cb98596218a5dbcca51715234e07080e50f1d232617a82f1065a2fea44cc2f505e20c845fd47c5976e059c2bc444f8a7211ca0d2c0a1225d002e47287c5034a233416c82b1025623240d288cd11e6234447288c5113204ac16c825b0032095c12c800b0382028405f844f08020e74469828f1ae235bc1aa8d728f8b229416c81a5119a04ac15887c5119322d420382cc8f8b226411a82db118a0b6406881a5119a107409580a1089e10043e288d2889f070409588d5081e113c22588dc914f149c2e3909c912b35846c683091afd1ef618f8dbc8b8b069c44a458ba4c61d345be422f8b1640020d2c1a5114e04ac1eb82d904b6095412c88c90f0222640688433118a32e414788d308961d2c46e88e5116a069c2e2822f01421ef241fc2412162050c21f45cd8b8a20fa0e7c22f0b9a073a662cff324e132fe481819898ab174c0d98c54962b018458a4cb58b8a32d265cce71196737fc17d84331ced325e48381f298eb090c05d85d518c725e40f94c55848641aa627c8531016497a623ce350616382261dc0e5004130461c991329817090410b81f117e302c405b8902912f17440d98896907f069c83e883f19a52f6e652850924f12f460d3823313712f06297823d20e12ede2bb8b8b0de20bc25cec4eb0c4e1e425bcc10d0a6d2bfe04591148f931c942de87c9108e1da256dc75f0ea21c62416c13310592b660598106946f171c63a46398c72495a4ffc5d503661ffc25c80bd09f112de1c284b7238900360068ada81ef003407b49e1801a4b02395c00d0e55277e00692a884e7003413949af801a3fe24bcc00d224924d6006926e924f003486e4925801a3b3a490c00d1dad247e006922e923b003490a491b801a42d248cc00d2049245e00689de8bb300342ec4915801a46ca489c00d2369244600691b6921f003482d478f801a1e3a486c00d22fd242e0069022921300345ed4907801a44fa482c00d1f21240e0068f8e8cdf00343374021801a008230ac00d0c29240635b859f0a8523fe2c588da91fb12e417048fb8dda25e41a2871a91ef16342c0892691e7096c12b83931a75230616c82b104b6095c30482591181236e11b908c918710cc1d248c186d642ec10b875707a922fe3768bf4917b1a6434d821d84360872204c25b04ae0e9c20488a89177483c7e748918466224243ac5fd10e90f6621383d89173037461d47cf87ae311a3b8c2390f9d000e145800285bb1dc416e45db8bb64aaa45bc61d23d903562c080d491532edc09542e9836a0ba2100c11d0401) (ReplayFast.packedGroup 6 0x2f0c8f943699b3200ec9388423116203f4082869b0d320b2c939836919c2448c8e983bd042e103c80785d11f250da621186b506d2499c1145273991a366401d927118de337c2168bc3059245cc08091f2a4e30b2464691731162041434d869905960eac932926f98de304c4c58653099619b42fe862524de0bd410084210aea3f52937c34d194e102a6ccc2c9191a45cc92688b102020414165807900b201545e19265084636641728d7324ce47ce8f98e8b8f8e11e40118a2305523a2a933c6f919360eec195840f03be06cc42c5265859649661d58cb91321495e9058f04a4a7144c46b52519b9a2d0a927c421045147e608180fb200e20cc5ae49ed93f227b41bf89f0a13f02345ba909f2272180c030513d83d244f4209447582c62dbc0cc406180c2058c23a4ed5a3f234ae695849b091e3b52925c3391185491e12a904716863212695cd2b091a34c2921c02b0236157a09ad20f07560e9c1238199026a041a60cc37118320dca91ccbe9020e28f43019056a4670a8404a8833191948be4828903075548b61968834826b04d40248910a27b0cac89e521584b201bc0c6822911e2025479f4d99901e3662905c06f1226461e7a1840ea2c3102c20983ad031a31aa720d187124928ae5158e411c9e121c68b4d21a2c234842458d24a40f02e49034fb78b223eda903c0b3120624741d551d78826103c1908ca69d8335cc114818d172d36666468d15920a448a32dc65b0e692afe48180210056066a515cec1093211fc68a4a23957e11fc2458d989437475c5118a1b07d228aa85dc4230c2a1bcc35a90ba98931df438b8763240d29be5388a6714b603545374c07980e0aa46245209a42e2a6a903c77d0e2e4a4c3ab8dc6a3eb197c93c8b8aa3e746448ac92790cbd47be4cc899f070a26aa8f6ca79135a0e1c55d51e9950a2a6c1bf8abaa3cf057453d834ca2f739a43b390dfa2f60a7c478860b02c61bea1dfce6921be108431c90df077e28f28f2c9a11546313c54851d986520cd41b74291a3ae0a421e5c3cb04392406480855e9687091c0a2904694470f6c1fa8a22966718bc59983e91685475e1f983ff07ce2ce286fc29f053a180c86f51d587da0fe41fd8a2aa3a7194433641ef83de37328e6c59111b5472e379836ea38b0e4c20551c3843e08440cd51bf828646de0a4841298c3025463051b58b0226928d9c06b12a537362098dcd081d468e04a82a283ff238c45a88e511ba1dcc11981fea343267c2c28a94a3270dcc3ab913ca30f01040ce517f9f76104a48fc0b90166247a48cd04507a905160a28918a2f70efc41986fa95ff010457f4fbb85c6103a51cc0d712191e4e3c985cb0b7a28e2596cb2d1f753d4621087671ade3d42835c90320d5427e84f88f09dcb45cc85a91f701ae08a2770ced10e063cea76ec9350e2d373619083d49b0b37347708d851dba04bc772513f8c4a3c924d7c0b1135d39a632e913e9c8b04647cf4ca78e66329a673cba90e691f1e3e38e6919ce39128afc07d011a100c14e515ba2e619548048072a2a344946de514f9bce40528a5c94706f224aa86ec00f21b945262218474a27f0f0414f513d87aa103a89bc4bd1f5115d62ba8503045139363bf8e4ca267110c239512f848607ca896c757077a0dca892c757077a0dba703c3950da61c62185ce271c0e0c2c6d94eb39d662aaa891c37106e60c841d6509985620b640ed80b72131446e7cc8b290da60e9288cc39321a1445e1be8a84a0a735c414449ff9f1627fc82947c583f61f1288ac757198e41163288f518e5a185255ecabd0dea18525bfcb7f1ea2411472e510f9c72125c71e4cff8baa103a4c6c98d19fd441e3138b9aa1f315cc11444718c7211c2379c6f70de6185287bc2b105b2109414b83bf120608a287ac72b13be16d2343c60b05e91a0e15882d90d0e1a0c877c9e11f31439e32d876695c72b8c3b8416f84522af40b750e58e261c543b34cfb893a121467d50e38df61d9a870c6550c29437600b816e9fbf03dc7ef40038006405286cc76707aa1ad437d50cf8d6a3e0a85ac3bf012a2d6284fc3bf0451426621289031df915d603085749e4b2ea43334ecd9d9a426479287051e39426638187071e3d423684c8d90a10f12442468f108f1b1e349218f1508f63c0283fc66f16b93c1e59884f105c241fa241c4831a7a423469b4483a10e3c1c2418f14a10f423484350999e263c246ed812f1e1d4236240849b1a6934a67658d292117126c762508789123c026cecdaf21ee3672841cfa920ff49e423e4ecd9d9a3b2c3808ec6a0e32ea433640bf811a1d8414e408b811602fa679c63f19e541ae0da82289a370a244bc89050451344e10c821103e933b66768d1b1a26126c71e4d1b891a123c68d4c0998120fcc1fa89faa0bb0c4c8e5505b82de08a218fcecd063e37227d6cfad1e2d41464818c6a8187011427a80c2a09f06540c68e08a07f0654819c18d045140be716849b1a2138d618b8e34a04b38240614fa18b9642047d0502397ea1c743128934a03f25e41145007820603ec1144f4f80a63d3a802c48509024912801c0bb1ff9400612181b103e53ff636d84129f83240c7e04ff98a9615e2661c41319860d327f3c9df0b652cbe2948b2e9fc31cac2d74f779eee480227fc4ff13d53f7e900834c965f144c5974bab8c4200cc5d540ad805e)) (q (ReplayFast.packedGroup 6 0xb6e0ff8902826b00741238019241e46fc0cc40c78596007400c80c7026a05842118c6f048e1d5c1648c71225a47148634135803a031c3c38247003204d416d81db11fd0b6e00c801d0f0e031c09a81610846401a09ac1610846091c5f481070592338406b80d91dca04d441690311dae0d845d94135a4a2104a063ca0118de00741238019026a0274598847501ba262c5e180c7172a082c16d85ad106644ca16dc24705b6066223ac13508ea1d7454881db08f12a46637801d048e28f400c8b3108f911d609a8a0118de0074123801915222bfc45e903b08ea1bea548c1351662027454891f7227a082a548c135140231bc00e900705b7058c37d8ce0826b28043c3801d048e006434c920f020e068434d80d701b2132409a82db0ca22a44123810701b22fa4907882d206244bc02683a7064224448c58bfd02452a4600c8787003a091c2098b43066e066216dcff705b61d9a09ad20f0f0e04d481542db848e041c06c82da91ff104c57f8faa8813091c907819885d73a4c1548e5082cb00140b2844285b738ec23e412d81922ab200ec019081223fc16586630cc2007427a84f30d32483c5f482c90d3604b437982db224619048ac8d48825b0bac1d6812d19fd007600c840911fe007430486f7123a448c320847c803b006420488ff05d60eb419c833706422a4412c8257003a184c096865f19fe02ec27b91d722a533fe12b8259075a0cdc1eb920f17d2235489188e50eae40f42de8dcd18aa2372548c019081223fc331866108461bcc48e861522462a4405d840f0e5a3382548c69917d20b2434d82871ea228cc20742eb8cc6198421182cb11821bcc48e82eb239633841de9011081e102c1958c549183095c12d88c106d6103c05d920e85d7185448e82eb2395247648e920e85d73d34175840a95132a444d08237151117065448237134e268c2e0899c951343f45fc8727151131c6143800502ca017a47fc8ff0c4e474c2048423003211740028ce10dee1be48c88bb988e6352247fc2cb11fd288e211800502d205941b58a3322fd23fe204801911fe0eb4190847d18de0b242118ca50cbe11cc236800502d241040b28a33232523fe6378fc305921024211801919da11f46528cdf08e611b400281692082059469390070552367246bcfc3246d102616583ab1972102223cc3c3081d10267e18019246d05966388be880330b2c08280fd003201c40b281611e0a482c12b825b11e6102469d416581fa0b2c1eb816508f2235446888e511c61dbc1bf842b1012213c2c68ceb2096235c2de906711b911e60b2801900e203f408081050d361a6416583d7241611e427484f3237e262c89788df082610843db82f7045220cc619818d16ba3e0435f847f955a11fc6c284bd9dde120476c447fa3d23e844f6447982ca0b2c00c80712416040423c8421193a103a23cc8ff02ca0b2c00c8071241601bc07e81050452240c20b846f0045105e25e898a804711e420b80231e5212047a04417a49211fc20b48ff859623fc00c41658f0e0064656807100de0404082869b0d320b2c0b2865318de19b42fe8a23085a1bec5e18c691faa103c20581410ba2318a511c019195a0b2c47fc071241603f40828833054a01b20b2c98b0592006407e8101020a1a6c34c816518de2066609857f8f8e3a2c23c8a230552492423f8e8682df15fc93b861482cb47dc32a8e690ece31bc33685fd21bd0066082869b0d320b2c164816504ae471c65290c5178617e4301863f1ae2474c0b7801886d339ec6c582a91c4909ae74682a91b3d05be64688b11f222ee44838c551faa103a00cc2c9059605948e3810501fa1a6c8628d7100ae0a0c12b8699020217e48e980191c3600fc6528e6922b23a2a0b2c0fd0202041434d869905960b2403383d706d21984331816f09d213b413588ff0de6448c10b82db0c86448c0b68165042e108c6468b5d120e419c42c42db8de642ec7a883ad081e0cdc897426b8596019c1eb8cb904d6235445282db239a238a135c10106d205bc27482cb07560b2420a8cb91b0609ac8c88fb884d709ac02c8079007632341b4816f020213b42748ac10ab6119c378c5390d2d09ae0b782cb06d213a492c416f86d2198c33080fd0202041434d869905960b2403383d7003209ac01f816f11fe1bcc68a416f84d6176c926816e8bb700fc948416f85961a6434d83690592041408080fd00320eac0b78cb922e6133c07491911db24014777426b85920b2c34c869b020a040407e8369003245cc267806707ae13e42dc85db11aa39d447f88a505b6239447183ab11b620643608fed0e02360c1358e248bb70da408084f905961a6434d898b0cc619842ed86f3224605a40b6846f0c863d4467f45db82020b2c1d582c90d321a6c08280fd06d200648b98cb91b0613e41658369099e175420982f71f8633d4710416f8cc605bc0028d9919a61bc47a885770bb63f7c2054d998dea190a0b7c66f0e8649dc3788cd28033198c3308007001e005c00c8d9923ee31847348ee50ece1bcc0b790dd0dea334a74bce97242236b247fc25b11aa39d432f88a505b6238c47f88d89c37108c01089051c3608a273ac8d5114a0e244714e1b92f206d42074d99813625e40dc840e9b0739d46c182a91c350da665682c9191a45cc08082cb1b3200ec9388c6f06d20eb4190865f085a) (q (ReplayFast.packedGroup 6 0x11da2d2d13b08f9112e17183cc8033006434d80130596112c3138b311fa611743368ff717d2305c00286531752302471d848288970064164801308960064164801305963fdc699847d09ff0d046049041048648e2225d175068334cc67682a71a4d08067418d95055238c200dc07123ee485200ccc6f0036262c60980130596006465685aa80370b2463780130596040400c86091402006c656807100de03f4082812b0ca6080494b82291066063c0c6842d06a22f0c1a0401d8caa408a00dc44b00260b2c00d83ad059232b400c801d18de431466f842d0b55006e165801d0d36108c3778ba9089619b4312801a899306ec0dc873488ef108c4828021045204741b943419402129c26485a5002e286c17983411c5238ac23b8e2c86830d0488e84fe803b0b2464691730596112c1d281010d361d746469173195a007438f47afa4621ebc6bc82a71acd1ebe15582ad1c011d7665c801305960eac7e18ec71b0e0aac73c457f8bae1562225c44b020200ec1648cad191a01e48b980590afd16ae604878c8b4b10545fd8c68889704041648c6f218a32b464691730eba112c66f842d0afd112e009812b18de04041648c8d22e632b4500844b00260b2c08080190c121d744588c8d195a03f4082834f06be0d84171822919c206fc2d585a50ac11d7663780131402323445882c922e61d744c58c13020232b42bf475d82564a5c951835111320d3a304c42123ee286c268cbed174e0aa461c420193be3cf200cc01901fa0404082869b0d32004c0958a0104024054304806f00e2244c1398f050326063c268925c8c13080400c8101020a004c0958c8d116218240f889071f86013a304cc8d05960eb465682c918de431434d8699042e06c450381b306d64a8c4c58c1324c913468bc8ea5084239146d04201829e0b24009812b020224846469173195a31bc60b81b32546080223ac4d11b49006607e8101020a1a6c0098019025601bc038891304e607dc0c981891ef21c7a00cc69b0032108c3778ba9198e19b200cc01900260b246378101191a45cc6568a010d360b2c09583a508ea4a5c4c58c13004511d638c801d97fe15fa00ccc6f0d36004c095801900260b246378101191a45cc6568a0102560074225d2970403262c40c401d802604044588a01020a053c1a7918b05e9006621186ef1752381a009c2cb00320f5c00e8013040211d41d0860911ca235411f875d081e22d422585cb17f223723aec0bb241e4442304c47507421df412388fb0c120f5c2168bc324a6235446c8581242d11d61eb840b1152112c39188e511aa237411f88ae8403004c00e8661003208048114369923e483c82342018742104c20580bb03623272009c019003a004c3ae820107ae11d446088a511aa23442c7921706fa11e4695849b09ea0da223ac01304020074331866100321df438d81ff1ff9004e1008019002600720ffc0bb04863fdc9078be9020e28cc51c40138efa1a641ba86630cc2004c38987b921ca0ce4209840b074a400c12189c3036217547ea83bd020e47d4518915d03fe2442009c77d1dba4a4c304801308e648ac6a4426b84d611d423b8da305523a3a3c3c413081602ec12181b1084217066b9890c8403006400e82010cc217023aec2c90cc6198412c91f71cd224d467045c1a04640744c788a884030404100447982aa236a100c01d0cc6198400c877d020a03f49268c8d1dba0ce4209840b118606c46d08169121907fe46a88e5245623742de892c83df18943dc81fe803b007459880190efa11e400e8c6f03de1c7438f87af0eb907be00c8699003a02745b7820b0402006400e8b6f0efa0b2438b875703be45d40f7856288f3040400ec01d048e1e1c23c920f020e0364123902b033220b44ba4479803200745008c6f0f0e01c49058071048e1df407e84790e3a408c38f92970caa1d8c48d822888f30e840c691e1045100762e0862700321df434c91d31b7a441c500801d08ba00244c783c385e22eca00ec0190efa170431391d3003a1a647fb87670dda2fa43368653131636f4637910707ae37344618243080a0cdc2d0912f0b7215145c384791a920f0c8d045c1803a11f445e80190b82090c63782c9041a1e1c479c4130672103c3be9115189241046e648bd803a31bc3c380190efa408c38f86530ebb1bb44c5846d08f9170600e8c6f0592483c08381a11dca44ec2bf45a197d23fdc0d0914888f32a2455244759d2a0aa46d543c38b820b6e55785851359080631281ffa3a6439200ec0190efa00743ab8cc723a504d66cd82a91d11007600c877d059232348b98cad1162041434c8dbd026a33848f0806d003a0cdc1058c07091a310c1548bf6803b32b400c877d059245cc38c8345041649bc00e413580321df434c8dbd059232348b98cad116203f40828a010ec61bb40638201176604d419b90e503bf158c2af81df0b42175a09ac0190efa0b24646917314021a646de810501fa22c43b186ed018e08045d986db0e3a0062063cd7320b5007603687c7055230fc23b8c4280330b2c06386630cc2007400c81350176104c03288f30de50196209840f05c6446200cc0c70cc6198400e801907ae04d404e84f1017602cc05c84f71316103c21087b705b611d410c83c3117a06d416486990d3607fc55e80211b8e019431f828488eb02ec2078421200d) (ReplayFast.packedGroup 6 0x40e0818101020a059400988c5140231bc31292971736262c609926500e2246c95f4103859203f408281650036004c46282cb0d3628046378c8904f2082c207810300e2482c0c7917b10660d341de90d882070b2c0098fc3020509e65d08a568417322434d8105002623141058405191a22c453d834d03ae241a12ac8a1048e40ac0ce920f01660512105c4050282479c0cd41658036263a081ca4b14b226545268a470b8e0df462040d58cf219ec3698ada815309c4142806d851635c200ec0d701b21e3a00dc01b048e00744ba82cb00262314207842100da066420983a1241e481c00d8247003a25d41658013118a103c210806d0332483c20983a110762c14164821f06720dd40548c791726262c06a40a9881e10842eb91d7213e3522036c24701fa01c49059032803b006c00988c5003a09540b281630382091c0b88013118a0b2c0748caf020203f403780710326040c8b08c630ec60bdc2bd85450a7a01b41058915006201fc05487970f321eac3e9800112662eea12ac01b00262314582804f02060596123816516de3c9a0b2c24703323c345f88b528207091c07e89132065007600d8013118a0b2c1d0840b003a3f3c5f8920e803b091c07e818d1b41006e1528013118a007416583290756247413c841306420ce44ba82c905060954264801b1a9232948d6846c8037004c46282cb0756247416480dd13162f0c33e8415194a006c891810309de1d3c0b2432984f20b2c00e8013118a0ca2264c40f23ae06f439985cf082a16d2194c77d08260ce4191c7170cc2198c49a4279803a0a9400988c503fd059621182831ed900760b2801d054a0b2c1d58353075a0c8419a833705ee152416480130506464413c82cb0592262c5e18415194a475c00d8feb21f6180c2394165859600741d68321066a0cdc17b854907560a94164828323220d4c009816504f32bd47278f631a9e37ac75a8621180a00a413c41658486108c00988c5059203744c58bc3254a32940b281db0aea11da0efd0010815035657a8dfc803b077c3be82a506ea0b2c16480130d32189c88381ef1662474c3368fd308ba498c5f48dbd0ca63734461898b1f26101457a85b9003a0dd41ca8c7315da2b5c56180d515d50b9619c856283bf1a640f78c6f0efa0a9416582c925261c5c3ab86ef11860cdc172832322ea077c6e64323859231bc00988c505962fa4479847c85cb316412185a108f90a9600988c5059632341528329075a0eac1908323007e203c91791ad05ca334a191c2cb06520eac21182a50cc2004c46286630de6338464682c90d361a641d68321066e15244588101020a0a0c191840f0e5a226a191c5d509f20c8c21081b1192d0c8e20588df066e086c191856086530a94646877d0026231416586610cc63b7419c8786854b32b416582c9054a0eb41d58549066e0c841418023191a016462f84731316180c52f43238ece37dc2d1865a854b1a6463781ef252610b40114283976e197a12ac013136d007600e89b50b0a2bda00ec01d15da16144d9401da14a1dec5e288030a1e215c581908515c1006e1d58be9241e4a9489187571b99004e0098c8920ca483c5f4902d000e0b248b9869b059618a41348047000a404c12a801b07ae305c50d83cd07a60c8c19882e30ca2491c76a871b10c5006e0098c89202634cc0098c8920ca483c164862904d240b4002801b050e0a0c31f91d88037004c80990650c520b2c1348335205a0014644920f000e491c00d832906d6218c76a401b802618a413483350fd61c7200cc039172e41ac010401380260b2400c801b09ea45d408083408037006400982cb003600745f482a5099211f2152c01d17d2006c00c801305960a94264c4f310563022152c2c9003a3fdc00d8013059613fa00ec01b0032198c330869b0592004c165810501fa007427484f313160a9426490ff20523022264cc09025623ec0fc8f7d00de15342ab85790f5e3b748c842a58256016426488fb0c11007600c810501fa1984164801d208247dc919826b98be008a00ec01b1ac600743e382ad04d60a9c2468d76803b03f4082801b0032198434d869900260b2c02c8c0911f613b445c8e3b0ba60a943b3401b8032198434d86990592004c165812b09a22264274898b00362fa4907801d21fe40246c6810719a6091c4528ca5090522968b9800f090611c423788a5235a11fc1d588631a5111fe931854b10e100766cb902f11a2126c451401b8032226427984e91316004c26886610d361a6416482cb0256041407e84c911b245cc87f8095246632343db90291b1a063c7828c330036157400e86bf202a0bdc23f48d98026006444c812b0d36198426884e91316041407e84c9099e03a46cb87af200a125c78044c980b2176c6098c5f1c7611c4302901b1066047c26489149133004c69980130f1a004c00c86610d320b2446c84f9082a226246cc0fd020a134445c8c5f2466226646c889891ff0f2411448fb825607dc0fc803b12f123668438d968ba7304c302812b0ba61cd40d88da10136305c01d907e91a333dc460c2a91a3d22f66b482ab1c0522be15682a71af522a66ee8f1b1d523c646c98f0b1c5e0c1c09748a5878e43fa44ccd8f1c520aa473e4819842e026c48247b9a3aa284c1fa8a1689a347dc268475d87ce284a2d5c3db07e6287223bc0b1016e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18bc669416782ce2caa317c013001501b6138806c84bb004c166424f849e0972304c653144d128e29484a285671be415945d3848249522dac319063637522d1c36915e10036398800d00c901ce04880728b43024404a818e8b3b157c2b185d10a85166667a8f348aeb001c51742878c06003c1434549a126249a1a3c5b70a8a0d1a28cc58d1681143e08e822889ff005c0dc89cc89a31df438c416f82c6455c3b1816e8993134426444efa22e26b2268ca8707ee0f7454744c993f63b6c4f8447fa252061a23cca3f1bba38bc1838ea888573c7469c84891e0510a66f58e4f13a63ad220bc55b02362162202c9010ac50fae1f88a58876f2af43b3432995a60ca4564436b95ba1a7a171cb0d07be2b92142c2851365035606a83b685970fac44842c980be0a1a13cc0b1016e008210dc59d0ac505060d9821a8037104c77f840a8027004c52c814100260b2c52582c900360f5c1f883f707be29144f48a49048606c4171876123190506009801b0596292c13c8a59048e0f5c46283f107ee0f7c52289e91492050421081b118160daa13cc013148e26540aa82cb14960df4009801b0596292c52c83f713d20fc45228fdd1012213c40287b30ef608dc462858f0ee224b40c2851f0b72019c13c43b794060ff457943b5837220ca1bfcf050de6385a1b5d00723150da650583f716190ca61fb89fc856b0e844c742a5817624f2142c9bb07be26c213cc24303fe053c26b862e8437086c10e81b119cd09d612180bb020d095631384e90cd908c600392a281ab0fc41f78a0c8037004c12a8a570b1a035400982cb1496006c90b851f0a2608c4699425580260b2c5258255002609e452b827506ea035400d8d3301aa004c1658a4b026233ac28f8a4f149a262c2758ffe84f309d4009877d01aa006c699822f0b0229440b1847e84eb004c4ca837501aa006c69980130596292c11b84291012213c3bd8771187a147c118ca4f076e2932117cd391e3a126c78840d58026035414280fd0596292c00d88c5045e295c2c687751d8e0e141bf8a45148e1f54211816113d217641188a531f0a2024427864c844f1354113422f850a004c1658255149503560098995045e035452b422f850a019c00982cb14960e242c8877504ea08bc23c880114a2291c3f0827919bd035600982cb1496265411b8285118a1df415282b507060df45228a4701aa1bbc6de8a590e321c8c3b786bf11190ad6033847911d2291a142c3750202041400982cb1496006c4628285032601bc038827313d242048528809109e0ad452b858d18ca37740e28d92856b004c1658a4b0ef60b2452182b51786146452785c314a10ad63be8bff0e2e1afc5d88a58850b0dd403380130596292c4ca82b5050a176c2c788db08f2055c5238b8b14a10ad600982cb14960dd44ca8237085220043f082790fee295c1d585910eea1efc211822f02a6080c52886f90cbe306416b8a49076a1c8c670428580260b2c5258375132a08dc21488010fc209e407e810500ce006c3be88b10f1a163c5ff8bd911b611e40a98a4706e6108c1ca8dbd11fe2792141c6eb0e3d09d63ba842a84d7485c57441b59a7a121469a4197836a24520c0c6630cc21b6c76e410381922c1200dc01b0302004c1358a570b1a0b2c0818a45048e231413a8a4702c20a0c142819684eb004c1658a4b070a1dd4215880510ee1b8c6498a5884d7004c1658a4b00360956852880310ae231438e8bf50d7e1aac3758cd314b229342e38c348303004c0818a450596292c00d8995046e0e0c214880510021f8413c818114ae1dd42c8886117ce09520c0c0130596292c0818a45132a0e0c11b842910021f8413c801b05921df41358a4d054a06040a981550f76291a0c0ca45070608dc21488050f66231413a8181025207fc4f4427980260b2413c8a4284d70a9400982cb04d509d6522838300ce041407e847911b6291c0a9842304ea18ec11486b519350a960098bf50dda30a2145cf05193634ea142c413081620b406c8c6a850703f41238013118a0b2c141427984e2329415a8bc3149d09565288cdf148d059678280971229040e0b2801b0026231416582c90206292c52b828b050a09e41528a5117ce09544ca42a59f8a07fc207428594962314142891d08fa3b54652838906d626541958368851705940098a570206006c16582c9051632b41528995048e05848ef42a582ca040c00982c90596006c52b828b195a292c2c98389246d0a2e525828508fa3b54652838919be288c4ca847302c23b5c31e8064850b292c3ba88c500ce041407e8283132a164c1c48cb71322054c6528c2a84f3004c46282cb0592041407e803f0506203c2ed8278850701c492b42798d321a6c330866321761bcc321426ba436171c52c420b92f2461a081c1650036004c4628103041609ac12a8cb9248248da135c013118a0b2c08280fd007e0a0c450920b04f22c140278abf082e317c91e826a8507004c65c92410bb609ae76c8ee309023bba105c1650596004c5258a57149a291c28f85988207059400d8013118a040c1358255041509ae07e8105002623141658283114201c49058279160a013c55f841704d509e64198163257e09e2141c013197249047e441038d32059400d8013118a040c1058247114240ac3d6819d0442483c0a28023250e47e2105ccb91da9) (ReplayFast.packedGroup 6 0x1e044cb91050b860aa405089a313121d2c0408e908e77004c495852b1c9d1a3e0098387144628bc4a946118d7e184453b899911e629d43b9852904721dc4443884b0e92336a308c8990d7e184439d89ab13520dec323868f1336269c495473b8d7e1cea308c8990e7626ac4d489a50a52191c347861112560b144cb473b95fa14a411c8d3f1092213442b885b0e7647b24ecc8d7133b267491b899d13b2127424c8ee693b334c424b8d2c884b107c21249a7858a09ea4cec99d134e276452f4a0b80d629d43bb860f05521e6c69249d9933a269c4dd9131165240745058a1b12561c244d4877d17ea36f4376899b134a26b4495823d0a561db42f4884b1072435422f8d488e1314ac35f87091092213442b885b135a1cee1fd873b13b1286e80e8b290d7e08e41c189df1796262c3be8dbc93bf1dfc476871f22961bb40358a1b062634624c5ca9b07f6262a4cec013134e2674522899914ea08e42948d3f109a214c42d880b085f29e40098a7510f210bc52d82c514d5267600989a713761afc594901d141629ec4d485290e8326b400989a907f61d0490b8989133e277c20182c5133a2f5c4cb4a7b8d7e0e0c52e83d707f6275454d4a5d86f20e0c0098239131623b41628a81146629724c5c98b152e2a6c69f88492432215c39dc7470e75269e4dd865b8cb63114594901d0b1e282c4958581134a1bb44d68bf507f626a47fa90a9131216f45be89a68cb731140098625165240742c789a90b0214a44d286ed0e3e1dfc4cf8a0b0cd60fb411f8667135a2f8c32d89a693771c744dd88d6944f1a7452b8013206e3bba4ddc71d137605f67e1817d144e297e4a28999147314ac0358d4e944f05f47e18a1d0fcb288c49589ab0a56289c8f6417d9f86226400982c502fa26644798a7514b619d43f2417d943a28e40098899058a05f451fc9ab0c8e26a251ccf73062a0c5c72d8c831be505f61c3817d15fa2994519c5290cea4862517c52b1a9d289e3618f6294470e1c8d94a1d9aae0c5418b8d19190a342250dc37900d62a1453f852b0eda055c5714a0b918a1dfc6de8a45140f26541bc8a46939b036c80449bb939a281c38e89bb140e1c7450d4a078e3a282c4e68a072482284c5224a07913228747da8a77140e0b1c7668b11055a0a9c5c1870323f6126c6ab4a1d9f86284a50bc77d05a9282e4e680130e3a285c5058a1b9f86283250bc0131f86284c53b88f31d9a3dcc7b7873723d9284e59d8e2f0622397218fc31f1c3126fe3c089be941b3884763831b1de1282e7da88f31ddd281e7da8a770a5e47c2501c11905e527c64ea89df018923164628a4493bf1dfc4df49d584961dfc21e49cda0263f447ce49bb9f6a48da4dbc9170a0926ce1e783d1052e3cfa33ccc89018f031c212c425059b19e416647cf9d7637c41838e58859f1c546f387ce818f01ec9268c8d002603f416780c7075626dc37c816d171615ec02c85db136603dc28492ad158126de03d8013059e03f4263842d004600fc313880f0da62b3a455d0270a11031e063807b00260b3c1ca807b0026323492684c70e6222ac02c85db182601e428489b180761822455c07b0026159c335810501fa04044588c8d249a45f45c588ab007e189c341880f159d22ae44d8c4b120e175445540c7874a1b6c03d8013020a03f4458924d13620cdc06385db0abe26dc4e640c7a49a323406386ed0e8600fc01140c780f6004c4d8810501fa22c492680c7136f0b3c26390b5136d26c61d286db00f6004c167810501fa22c44dd80590bb63e2c4d88079058600ec1a7855f24020f144e6d0f9018d26ee03d8013059e03f492684c7136e09443138022936f40d4420911b058526ce4d88c0d00f6004c16780fd191a304c93c8603183243c24d8ccd7162d26460d88b58931714a454b4129919204a451a49338922394a493cea7060e376a490c3e92071247e18d9204923b3eb471648418c0640d4420490d8782102a3e7c73521c919e600982ce864b0c9433c44dd8f9e311a23ac4dd08e91d863b08e3280370d8c00d420f842e083a287c25b12f1046608c850e9203004c335467b8cf6190a47fc6ef0e2d23ee6e98e25060e3a8a3dbc7b711110bbe8cb86b1023b047408c924f05dd23ce6778a7691d32a843238aa291bf0de454148db94ae31ec4ca462da14218b438e46578cae439a46cc6570d0a43ba297c9450a5e29d2468c52915412326294851313a9231663f8994914b0c1418d8e0e89b33ce426c8f58913347bc449c893071242fa449cb8f153122466de9052911b0ffc1f98b1e8e53045439448758a1225f2435c65d0cb24392430cb210a5e2592398c7150e6120b67898da9038637b226cc4d91b55200e6d681c31be113be2778a9a8fd70d447dd834c8fab1d5c3a687168f8f37ac6d381c31e211af63af87590d7a245a3dfc675211d0b2e16589e88f57351c4fb42cb94b20b2c5244797a52e13e22d3cdeb1b4e3d547af812f1eb9167e2d3859f09f11e1e31384e923fd1dd637985488ec31d8418c83011b891d8675683071bc11cc63898ba913c1083e10781f0865f0c64197472f8b7e2f42139c12b04e503568ea80d484ab194c12a471b81624262369c01321651aae35888c88d3f04ac60546958a2a1a5233cc60b10e9197e11988928cb71cbc767464d8d6221aa0ddc1bb1e8d18fe2128efc8c77)) (q (ReplayFast.packedGroup 6 0x674092812d033e1c7435f81ed0426292c3bd823f14b2050c4f4828707ee172c132905f10a2294c7bf92b114910a1e4f48a4b047e1dec095901d14b220342e588512046292432a83d283db07b438e4213833e1c74096817d033a084c0f6c14303d9084e0be819d028605f40ce819f0e3a04b42ab8c091a65067e109819f025a05f48db819c842743ac0be419f833e295c0968a4b02fa06744f48149148a0fbc1c2858d1d8d079e2e18e9c833f05f40ce8149190a051c0a1812d024a104c60481e71d9a27e453b8a991576067c84085cb1d4a1dec5fc902b10a20b348868ab31d5e2a320f3c12d02fa06740a181490826155c699419f981227e44a98a99157602842e5847f214904b60be819d028604b40be8249033e057c39d819d002619ac473824915b21e3a096c1e702fa09240cf815f1fb6084c0ce800b025a1c74594901d0efe18946f3876709fe195449a412d850e131c0be8249033e057c7f8812d17710a1e0be8fdb0f023fc40f382870822084c34c914f0596067439d824900563e7c0cf815f058e002c64187ad028e1e3c09683bf1236329c619887504aa15fa43ad0af10e90efe34c8c8320820efc4498c9e859705f4124812d018a13d424741e782fa05160ce814302fa0a5c1248567087a1d3413b812b033e057c0a9819d0e76084c0158ff11fb61eb446d8a5713d2291c5288a5904661b8c2c185cb0ed20b2c42583d3028a20e40f382d10ade3ffc62e48db82fa09240cf815f1fb60a5c263856704ee067439d821300563fc40968473050e32142ee82f11d4a29e44f583ff0855079e39d819d03ce02341238e40852f09243c0843c828b096414b83d1028a0bc2406ca4b14aa250c4f490d314b1084e1098221033d079e12c8041011a203448181e689ff05240a184ff0f1d224e55681491f3e155c43aca6f129a3eca39dc21120e913fe27f8410850f48fc0bec17d131e224c143887524761cea43ac89310ea0a1c0be899514aa295c3bb88630c8e1dc47778d55108e316c34e85f5058a292452c8a4304f619d485c8a5090eb05f44c782870026224c43a923b0d3a34ba43ac013050e0b1c34e8995128608e452b8a430a56322c068906e90c714a452a46f783d20312143c8930dee404c431828710ea03a446d866b099e266c92248db8c4e094243ac6272026227c128899d10ea0b4246bd1730f5d226605380a5126d218e1438b770ded21166518e4e8d131a2446d4287908a0a1c80986f79126123e8c0848f1aaa12346a1448f8936123c7a04287912605f437b828713461bdc4498863059a19fc15e8b31113248dc914851f2301226659884f12105218e37b8893058e32946a446f7912605f444c88d713160b3491b88631a9219fc37b82c319be004c00586270caa1bcc12a83710a122d724c5c2c71316100487f89a3933626767278da705523a424cdc99719460aa4692849b1d31265e9098dae9317004c3d7822f2082253472788df855a369a46bc8991126237c46b4947973e322a46fc2c71b3a004c6769181129a0aa48208d2091332cc444c48db81ce0b0a44cc8991126235e0099237230214ac49589530712252244ccb3102fa224c17b878124c2004c06284cf19da33d46a18f4109363cd237bccdf043e3fec37b8370912721147e1485d8baa053c2b14287856e1b3c16685f5053e0a1c14e485b8b1e46d23f7c3f507b6271a367c2b70fdd1b2616682d501b60b0a2f7c6cf0bde1b22422c98f02f920963b58cb48fcb173c4224741858e329238fc31b1d891c262de91ab1782211c102883d20f901a607d80688d1f275c412885d24d1196e14c82cc8c230bec18a8ebe8bcb0aec89545c39dd20c2470f440d922e0b82134cf8b197a496a0bec17d11b605f43478a4504d223144768a0684d326542c7871d1a5e3bbc24a85511da505f634785b9081a3f0c0be8a7713321dcc11c85e5109a214c3cf880b24be29ac13480130cb509a64cc823914ee3f0c53a88f31aaa221c0358675128a0b1452d417d881a3f0c2e18611143a05f400987e482fb10343088fc30b8605f44d589a90c8e3dcc18a8317162232146f9417d881a170c7e18611143a22641c38a2311be05f48098f9d04d20b1464f80050bf209ec239417d8c2210347e185c302fa284a308c40d11ad170e206868f0b723f0c2e18a77133208e491b889318ca184442680130f3e196e4a282c700d614ac7c68a5a8b8710347e19131246e170c44c46119f861842206c40d0e3910be29489c8881b103434785b922622ca480e865b188a266411c842f00261df44a28dbd00d614ac61385e3058e213452d879f1f1910be4cc85b914ea14a4685884d10a6216c405842f128a01ac5058d188cb71034898868f0b72196c4a38997133e1dfc476871f13361bb44d287091352004c495852b047a178c425883921aa117c2a88c9e8e131afc38485290e8224aa4a3d01d16520de44c580130efa36f451c894693171afc4c589df0d7e27541eb8a5c931708e41c1898a932f0fb481e440da46e1a3c2dc899d081a2b6c8ed858f0b02269437687670efe1df44cf89971351267634785511da9265e29488728d1f267434788dba482236c39dca271a5d1a3e4ce89bb13b23f0c308801314be26ec4ce89d9113244c47e185c38c220b1c34789ab06f6266c13d89a50e76004c495852b0eaa21343cf823d0ee6) (ReplayFast.packedGroup 6 0x2bd2252c12b009e2bd42528df11ed639647b78f1b021a187422081011b5912ee80d8dc30976277a57ac24710da4b1c48a44a580ce004c22884a4906b1ab419c812b0aae2bd20dac49d03691ab631586df0e2215442a585570bd6004c31586df0d5a184c41a83750d7e114457b806700de01c47f38aad15da129641684a50f252bde31586df0c262bd612390c915e9174e2e980bb237920de6f88f6b1cb23dbc3e7883695eb041c579c247237a01140598cbe95db1f3c4798f6e95d7071451a44bb8dea304c02c84bb1c751c3607e817c894b14a432384a50e192ba610f812313e929a653489e895cb17440fc45e98eda17a2446c5090599026e94b809a8f8b2e2c3e247b9911a1ee2571c5bb161528965128f9e867f156c19f8558926f0314020893695c310947924add83ae05421dbc425076d27ee09a8e3893df29a41fd89fa9243358c71444d98e4e24821fcc3f907c227ba23ac47509b128766f68f651ca2274c75b436f8dde0dba2e4c5c70b9227ea38fc9710e3e29da2d0c5a10f1d272e50e8f1088eb11d44e549d793ae15e256cce31060e3aaa3b5cf2b010914763b5851c95af1d8c84447dda2f20c42317c62f0fb90fb61f68adc959f100c88946b78ca21ada32cc76f18d90b0632c82c09597096487049238016004c49148f58016004c47a48e18016004c470401988420062561c2571a3511de12184768207040c92043478e560d1a0b2c24702c92af62c78ae28f4747dc8ad451d8a3a1e8a552c5670ff21e0c8714a95a22607dc0d78b5895230aac8f54a3b9cfa0aa46c7482d905a29042de8a3a917b2cd485945b58622314475242018b6a22f410049d7842e087c4eb45c38b8607240e38d5894f7343c6884a6987fa0fe452c43e387c62922502cad30b9627f240ac007102917962f2876687db0fb41f083fb167125b60a6813b004120b62e585bf16e11136226882c835b07d40d681b30a85170e6e48ec9038a36022d5c5ab14090dbe2e1836e914727d47d4475d814629321f3c9eb148a0f9c534431f948a0c7618e831f11450f661ec8b190eba2b2249cc0a1159522be052893885830b0480445b5915e080218fc2ad054e35da18ecd651bfe0aac7164311863a25b41888e351b690c46188830f1b750c7618f85b51c4e0c746d947638e9e1d8a38fc71f189a0c4418a8e2c92e347ec4b891fc8e3f313438f8e1e92e31c143838f6892db0c4c18683151bc525067708f388e033bd477687011de50b4e07182d292770464176451194f6144482a8db8815f24746ed8d911e1202bc78943dd92e224ec4b683dd12812a1e543822e943b28746f543f787ee2d3250ecf5d021a393c6d38a1d1ec1089611287651f512a3e2269188951312247a54a87892e126469e4a85942a2c9253fcd511eca12747af4a7b9bba3e8c71746bb9f52141c342847282431aec090896894bf3d3c03a4a5d80ae140251ccf111e2a1c0478b45179ece1c047b244db89b614b428b496993ea259e48b8fa88a2b326c0f944db92ce14544b440af89b602ba226ca13089911a69618fd708d2288a4e4c42323c5078e0f181d71ae5204601d88108677272419d8e3f0c3238f21b0c361077a1d9a517c9f50a15289e294879293c736a472889e31d25289621082ec8b3316647274a23804227d489b4a1f99ea3be250ec61d0881249e2ac89270a850dfe1d6837f074d11fe0f0847e943746ac5b646b985da1ae41e94a13838e07246ad49279cbe158a180c92706320c046e044939576172c4fc41ab847206aa248ca9b1576313c4d6448f843208440f84373842e0eec1b941e5891e07942498491093a3502249c1e51e72124c6a943c986be0d841e4821d0451282e20f842107dd0fde1fb8b7286070c0c6db4a078b9627aa4d3c52b0a5225422b0c9a70ac1280e3b9876d0eee2dca4fac0e1187500769078247020e00740cc49df8ec615ea4ecc18b0451229645291b083cb126424584971a8907660f281d904511ade35b8bfc93af026c33749cb9e6213546cf43c984520f2450149c98676188430e8f44938f466c55c49c582c615ec3a789c48b6306cc2d849c58eae1d7c1db45a99f060bc40ae8198823f047c2d449bb814603c2499c933221d031e1cf83a1018d26de2af89a783f61372018c0311ac9229645291c0860b269c4db8305193126de75f83011cb9269e78f8ea9061238ba3b1c7570ebe1d8c1db49a58ca63cf208ec11d05e1268e8be8f8b0d11266e1c983910cf1247e3448f8b194121864cd8860923b247c48e499b8a4a2c4a48fc91f1caa0c746db498b828640c249bc1e12049236e0eb903a913302547c745b78e5616da2d5c5ab143e28920d2c23d0349224e5258a57070a2912379c6f3218d21d686a8a94812302447304871817a02d448148519c12451240cc11513c920366ce880d1a06124467c480d892612746cf43ef85220daa1f5c3ef148a0fac52547198e321ba4375863a89633ea44db80e508e50f1e3b684b083db0f1c0f647ef802a292a3d6c89913e602844a5473b98e625222e1c21f10310b2e52282cb14f10fbe1f78a9b07da29e22bfc6431ea113fe5998c1e88ff04ec0ea844300410fbe1fd83f514d50efe90b8a4a85970ffc4f542c98b9627d2143c7ef13960fa44e24265843e21c2109d0f7081507b632e8734833f01b4164417d82320bc2096c17d0f5a))) (q (q (ReplayFast.packedGroup 6 0x3061b4810106d232b41b48457018201c47cd40c180260da4038806f0032030412381b50aa6139c0cd821f02ba058c0b086bb05120d4442f834d12360ee409182c5081d0a260b0816302ba1c74173825b05da246c1dc831116461c7a0dac01901820da438e845700ce06d40c4854d0512406c6e1874f08be12ec47088b511c608cc251428986d206d40a480190182004c38e806f01fa13a435d83ef04b623dc14443ef86d201bc07e86bb003203040098189048e10941148149032e0b9c2b387ec85cf1c7455682898e3a0a244798b231ec10a2638e8fb316ca3a7c3088b10836b004c1b4807100de00640608247033615740ae816302c206d442f834d24020b9c0e884c0836b05840b1871d02e207ec556828916fe281c0da43b598be304c37a901a86d30064096433d8e0e43a2198c36907ea0fcc520412387721a1c7f1401986620404198807100de063400c8143048e09cc091850f0c7e0cd2091c33100e2091c00c814300de063419e91ff0c02244c6318545024624441a1c42504510cf6123814304e631d416c843305620b32198c0190662050c12381990d3e1c6c19ac43305990cc645d801980320cc40c9812b16620072198c97500310cbe1ba8a0510e6163456483a314ed0be612382c9820e036c166401996620062105c6b90b51013e81b8a56803310246648071031a0304123855d00320e4c027812b059214f448889150416480c1da9200859303042ae80b30417404c1a740b3a40603e2027c019073a0e84060855d0a620dd419a8321009e14e429e8331122a01c4488824700de004c1648a2d0166082c419876514460be46658bb515d62f82164c171065e0b22198c8b511aa23742e688e4865f300c62b8bdd13a633a2164c071122201bc123820b10650a265568df11cb23dbc4e98eba837701c4037824701fa0b3408d8229122a150c04a8605051239fa027c019074206ec556804e837700641908335073a0e84060855d031a0dd40dd82c9065e23843bc88d4865f063400c839d00e201bc12380fd041608a217cc9c70b961eaa164c8f701d646620ddc171059223dc0dd42c99be2396475d8f7100663f345f541bb80e201bc097c20b0c7e0b3200cc0c10aba06340b8801304da0064836812b025e107c1cb80eb03f613747da8aed142a06d2097d06d02560064060855d031a0dd41d389c9025e059603882470a7a244448a883302ca06e444482b30a1247d2097c0c10aba04ac075826d01f2137400986ad025d06d65bf88f31ee637cc72d89cf1d7904be1368013155a2bb207cc25b01d6325200cc627003102be04a86c8803303042ae839b03f609b41ba818d0746104c26e812b00e201bc1238171002647fc8e88f990faa03ac00c80f90a7a24544888a2310662c8c0dc8095012e0c741f780ae81f307ec13684dd00261ab4097401981f202cc7608019023606fa097c1fb04da01c40378171025e0fbc252412f825626cc16640eb848e15044368914803303e47048018818318ac2ab8551018206748ff80eb01763582075c62b0aae03040ce91ff0aa2152c0da812f05921b540dd80eb069106ee315819d23fe091c0cd801302c2057410b833105ea06ec21e874d04a20f4a0ddc19d00e2091c0cd812b120602cc03f816102c6004c17c81bb067a170c3d58eee85f3004c07482f913da0cbc294844c865f2dac66083f71e350be67648e231de637446c4861d065d04be0da85570182091c0cd816102c6088409782f90daa004c21b8303a27e131c37d42f9836a18ac2ab80c1033a47fc2a8854b0593091c0cd815d02c2465c0ce8fa502c6085c038817100261b7c7f4830303760b2453c89c719a904be0da8557018206742a8854b0202091c0cd819d00e218ac8ff801308260bdc196834305f206ec0b0812f067b27b42e591e8825f361c7758dcf025e227c76f41bb82c623dc8cc81bb12050c0e556883685f3091c0cd816102e2004c17c8a1d0a52489217cce231d423bcc4e98dd0836b004c3158557018206748ff8247033605840ae821f042e01c445085510a961b6c368862d203a2ca48cb85b3036a04ac4ea83d112060fbc059812b14460c0c17c8b23151d0be617c8479092e1d82181cf1306062c8a0dad01d042e004c208825107a903062a885570182174c06083750aa2155c31586bf048e47fc03780710176315484a8c630672184c46686df11ca23741d18cb111a903062a88557048e0cf436d86d1073606d40c6870d150a04ac41a85eb01810c0e6408ddf02fa2b62060c0130f9e030451383018602383c1818e2c8f9f282c06087cf092e21ea505cf131bda0c64728470d836a063419e85510a964a141cd86db07460dd400988cd1ffa20d4356870c906b15442a591b922c62bd2386c8cd031a20d2060c0c10e1920d612380fd106a282c1f78229032f06e40cb48359e423c6c24b8f12836b155c3158247219206d44de8106836b155c123819902be0cf436886db073616a42f585510a964a141d18459106a2a140958af31ffe11bc23c80d5036a1d82542c33d0db60e8c2094835848e17ac1ba81710026233465f81bb08261ab41f584a48d5b2a1458e87930b021de2252ce311d56377c4e98f20867b1ab419c812b00260cf41ce832706ea15442a585570c561afc3c1883523fe063425d8aad09492a9685984c715492bd62a58557177e) (ReplayFast.packedGroup 6 0x31dc0bc8089031e319a220c01307cd10be035894a8847108c0ba82f2884714540fc42cf83ee06bc16743e3805e2c3c1f144178efa1c62204c439045110163d78214879300ec0cd41bf880206fa176cac50e0e1c147314289847a3e3208fc2190362047a13dc0991d9909ce1e4811c806b00d430f8794842b07e413989e882e719fc85941558efa41c20a8c6bf0e3904f600c82d482771db45ea8bdf040e080c104817282230e6413d40f980ce04b204dc5311f5d01563b9876d1619011e0098a03003235d40d5402b808e04941ba8019002641a40aa854d0aae026c0158079191a04042ed82c5086601542bc88d714a2265452a8157042900ae0aa8047005604ec598824b05123c8a04dc0191f86216c3bf926280570554023824b003200ac0a8833702562cc4791402b82aa155c834824b083e00ac0888113022a04f4162824b083e10cc07d80f9079a026c543811a82ab011c0f2801900f201640114047800e010402382c50866055446b843b083e00640098fc310b61bb4176871682ab0b1409283750032004c4ca8a55148619d42c78239042a221c0aa8a570732291a10ac52904290fe61cc867887ef459c2f243f3886619e21bec019002623245a2837d165d0fbe7ca80f087cf01ec09643e3805e0982151c25912060a8c15080e318d50f668048fa886d3404c64481e4802300240088076869f0e7403d433f80b2204219dc4670af90cc610c8ae8865f119c56b43298abe0ca40c487668653158c35b855e864b339453d82ad11810c7e43a8a7c8357291c52b81ab13290c0e5258a57189e2652034c01900d10bd62c789b4859f04ac4b642919efa40a4478427384e6357440142739bba364c0e28f1a848f1d2465541298032004c09440bf927604740d8872d017e0f4a110c08d2271087628b8f5e8427264c24141ed86622d441ff8a288377131c31388e704a224620dac20f11e2083c6d041978d6a07b43b341898ae218f435986fa82fb075c4ec416584260b32097c39d0599047e8d182c28237229418f40f9a0122b5447840eb8c7211ca06fc51f11a101c604b80710439036653a852114d9035e45589a2817f2dd405f860b0239035650f8e2c815f095c031802081370f9c1fc83e313d101c62d684ca80df0c74226891d13f9007608c80f8803300640808013003a06d400c818d00e201bc00e8143048e040407e842504e608a419a80af1225007600e81010031026606a817c803300640f2401d803a026c0958099043e035c06c878f01fa411a04cc0eb013604ac00e82470132058c0cd814901be108c0b240df803a091c04c8163033604dc0a480eb00e240b4450809b0256004c06f8277087a1d443358a230235037e00e82470132058c0cd80eb1142026c095818901321c440758071205a007412381630336052404d85b5110204ac450878f0026109416688330b42037c48f82c3032e2b6c08f409981d6007400c80990c1a008a04cc0eb00e240b400e88a1013604ac12380130132107c13b843d157e1d443358567002e288c08d8149069230bc36e819b05ea094433382172215046e2b385dd0e3e16d4591409981d601c4816809b003a091c009809902920ad4617819b0442046a04cc0eb00e20074450809b025600641238013025e02640c4c6250aaa1e3c0c48019048e004c21282cd0b42037c42086688133026c095801d1142004c123801901d601c4097878f205a1094166818f0132065c3ee871d023d04be816819b042e05740dd855f080a07ec1e8871d025d06ee09586250bba1b442638251252e246a0b2c1651f5d05f63dc8328825f2c5409788fb1d360a44027412f91e60f64765411f964623cc1ec8f148237189455240f982fa1f0451240b39e9223aa04dc0eb00e202cc00c801301f2046c10f815d02c6062433584c70ace239c44d89030f36026a08dc41f048e3d5a07cc0eb0166007400c8247002603f4212818f1e0a20cc114815d0826263c3c1866b0ace0c0c44d40998d7602644d140eb803a04b2059c01d01d62fa400988e7016503ae10b8247239102be15882d8803b00740578071205902be0758013015e0e8c1ce85dc81d70074057839d0746004c1cb8193003203ac4db88f30256158c2dc855f083e01c4037818d048e03f416282292486065c08f88f108ea29b407c8b23144619c408d8ad1085e27f208dc7af1b2e122c6b140f99ec20c7419740eb886602ba059c197082102be097801d031a064c057839b072602cc1c9839b00261772059c42302560064009855f0676059407c84dd11e63ed46f98f1d1b5e3af472d810b088102be21280eb003a04bc059812b00260e843c186dd0daa00740c680fd059a176448580af0a8e175c25d8aa4815f063407e85d9048e08a40c9801900260cfc20b811b015d02ce0958071031a064c00c8247069e157c192872905ea02cc9018911032e20ca075c42501d6007409783a70256063412380fd059a08a42ec8683032e0b3c435884081d7007409783a7025606340c989c91f3200642af80eb048e004c07e81bb248608a4057c883015e2452097c01d00e201bc0c6801311ce04ba17cc9ef0595007617c843302560072176c6250e2a1c4c79242e793260b0c344914c851310cc09540c18eae1d3489f40198182050c00c828902020672144c013003203040dacca9107d048e481878f0335)) (q (ReplayFast.packedGroup 6 0xc6472740ab81561a142828467044a3ea4108821f0332216a055c22503ca04c41ee88450156353c6f5849f0d0a14143208e6b00a23d542228f610c3a00a41268fa90a1218c43028603010602b413087cb0fae1e1413e8109021604341a98eb51eba193417892010faa0c848b840ad85520f6474840ab844a21140f2813109f612ac01983e3015a17b4310861d1ee635542a88b311ede265c26981c5010603b405584b4815b08941f188450066079437e85090c0617e405683d9166219b44cb822709e6071474b40ad8c6209843e987cd0f321e240568b31132d02b626a80ad0a5a03b43248d5487c7353424d8f5a844f265c113849b1a9a349426a82a907c5089e6aa8f5b1d3203b411344ab9a12126c6f9449f9662369a098c2250d0a3ea4108821f03321414233919107ba0dd411286851f52084410f819901c2032c282846708be0b84284849f1a9e12ac4d5892b02621dcc079899f013a10cc46b869c895701ac4a7894712a5127e1ba845f093e128425684ab09361dcc33b44ad8a5624aa255c2390f6112862958952893f14ac4a743dd844a04b21b6cdd7091a378219fc33f1ca6186c71c433f8c3a188c79c43298a560f72112c6851f52087c24f82250d0a0b847d4836d00f508963428fa90a0a190417082250a1218142fc83d909420864008928f00f60cfc166843b08660d3c61882f1079a1b7c19444a18d0a3ea410f849f842208641708225093d03ce29591dd01e5127e6df83c900f512562ea8d1287b31a14301841507b111ee71284811c39119601c8101251905665f2881b02b1118e6fd846508c63432232c47b1bd211946f7447b9bde12346fd4465995a13cc6fc85df1be9118e24d8dee88b70bec24b44218e4a16f481c43ed8a564242173c219042207ca143c3d7142607e44f4405d93261a2402e82e6850b0a1c14243d583d641da1b5c2d5059a19fc16141f78026155412181f7036632342ab803b02ba1a5c335415d80ee016477d875104e6335a0aac3ed02aa2c7c56983db163505561b583e907ea2c6209ec241028631f400c800b02aa066c0ce871d203a087c0ae83d5027a390c5fa86eb0cb6278209ec241028631f40aa871d203a066c10f815d033a0f54721813c87ab0064005803910e2308a0aec1b1230a118a0aac1b102ba0634635845b02aa1f541ea83d105720cd20aac1b108421c4c23d84650dae32740aa447b82ba006412081b1084200e46df445b80320e8c005845b0c1617f43588edd0efa04f222dc15d003209040a18c7d0742059600882f082bb050c86483a307420904210801902ba3e640b28a17038105760a1824118fa4ae40ae864d02c90a662dd8b5a82cb050c95c815d257643241d183a10362090400c800b08ca1df423d87d50e2e0f541e886eb0dd2167416681650532116c30a447b8032002c487877d0dae1c4c6b7866c88cb0e8c09e42c18a0a0b04283446385de0f52089c11315b9114e219812c878f10946fb4273849610f2137c3270975082600c802b0cf1070635a8272835300642ed91950026227a0acc02f05523052077c4cf120103660098a54813f0d242ab834a806b49ac53a401f931e29e2000ca7914da03641208019128a148c0a1823d0a2a178c42588390002007c53b8847107a00d453886e10ada29cc2e88f5e806b29b41208019128a050c28a876d0a8220ea00fc01918fa299c3ff8a7110763a1465d850e800307040b8853d0002099c43787a514da00644a2852301b208f428a85e31092215c0a18531021a027c00f8a77250a29c42998a790eda1c9428b86bf0d96157c30b873f137a47fc1eb9120803f03645368019128a148c28a853d013e04340e0817100021e94417823d0bc6212c43b814304821dcc00f85350d42148200fc0d914da00644a285150a7a027c46788cb006a007a04fc1c102e200043d2882f0032251411e8a731c922de444b86a707ae455453c403582b2080c1038773021a07040b8800104ce21bc3d28523047a178c426879f108e20f442588770352114c3c2809f095a03bc85b8495006a46ea0d4c56b02a61b843b985e3109621dc40b849f0942191403382090d9a09bc4c5401f838205c429e80010f4a20bc00f8e49078d007e53c8a6d0032251429180d9047a14542f1884b10721b842b7846308ca1dcc29e810d038205c400087a70fe61e94424882310ee214c46788cb0a66007c1e386c109c5007e229847b0f0a1c3c06681a9003e1f0a104c5e3109620e4423883d0ada14cc3928817040608242b589b90f92127c25586330bed15060338f97148914f60a18a6d0032251429180d91bd5138e2fb84ab09c5148635285330e1629c41ba8e84878f07040b880010f4a043453680d90032251428a823d14f2145c35383c68a2f20bc29b8725078d14562e38a7881b33ed45368a7901b2004c4a285230b1e16044cc8a710482050c4138e850a1f29ac1ba8bee81b329e453a80d90b1e16044cc8a71003209040a186ed02c64a144a2883b22d214c411e80670e1229ca275d01d16522242273c21f126e409401c90c88997008c60981e486330c6478844c18e6e17ba25dc6250ff242cc87285dc892f3b0c75c84971d7d01d602c807480d307a40348c3680ef01dc00c8078894b1a0427b89008947413c633448b81fa39da23ac4eb137903fe01c8c770aea03fc6df41798072) (ReplayFast.packedGroup 6 0x10940344091884a0242273c42509cd122e212848a89d7109427543f7884a0fda148c4250521011e212804681d7109407541c1884a070205fc425017d05f6212817c832f10940cb45a1884a24ea1b0c42506c1167621285a085e7109417941d9884a07622c4c4251389067e212819e8233109408c42f1884a0bc2060c425018115b621286568ad710943984561884a453a238c42508e1150621290528a7b1094872405f884a017a29ac42520e114ce212876a8a4710945614521884a30ca28bc4251479110e21284428a2b109471b450f884a1b62039c42500e5138e2128ce089a710945d444bd884a23c225dc42513c912d62128de6896310946e344ad884a20ca0c7c425031d12ae21286b4877710946b94333884a1d9a15ac03b101d08a602c86c4827b294452a8a4f0d2a295a036c23521d901965e28a4a80b7016c13b839b0dde00645fa82d480b70ad4032805b027a01b4208413d84921dfc0b0904d07361d642558c7c80db1094124877f06660e6c6de806d057e431446d819e80b7109403282490efe0584199904d07360eec892822900da016a032c6ef095a04f403244ad856a102a255c42522a22062070c0e112d9097e12f8f12893f2d540098972848f221c3238529048d11fe2128241203d03fe21280fe88f7109425d40d5807e035212fcea71e1e3be4716825f1e110b068be841505811186294896086db1184682836d1bb600fc6f0848101aa376223cc32f0d750db61b68dda82d710940b544619bb6126c6f04209884a0822222c9f70142295220fc8fd09722eba176c2ed16223882057cb2d015d10260c9867887f327d428343f3802600644d443e381ae0b32137c6a320c506d68be82cc8343366c0e18ef882d73f1c08084a2820f41cc01140ed8872068401e40d580b201da023c48f0369009e0768db7004e345a01ec433058a092c00980e902ba011c263803d04de03540b58107063a44ec77b411382260c72137c013098e011c125901319121694965416b802603a46ba82b70b1e0f8a06ac02b008e057421980e9191207dc06a831d07e605aa06ac39f03ee011c0ae843300320c7492083e2808f24048328047120213d4832810102ba10cc00983411ae9011e0158433083e133c05d84f5008e09bc48e82cb01a909be00984ba808f13d4080815d08660e7c1c88341008d05ae009866b07c610cc0ae831d058a0064009841f017605ac1fc826f06010fe6219802b12390f8e16283e287e7163c15b43e3802603a415b8a430f7e29521eec15d0f450f6644e90ce80eb00fc03a405b80b6283a19dc6f506750576009815c878b0bdc2b0437d85ee26da1a5c91709610c661228a9485e7010423f42f1848626ba175c76d0f91048612d812085bb109442842b7932a00644a142ab978e12e43ac81b71f12084451889f484c307fc07e81f71f121d645e34215840a25aa104c091054106fe3d689e90eba250a0aec251055600640ae83f30caa0574630866b0c520aac8fb879b003209641308c8d1162040408285c10411057615580190caa0854155879b003206fc33c86550032189c314871d0e3e07dc4e68c8d02ba26c466741bf8c4e19ac3cd885d0c520aac3cd91f7003219e464688b1020a0d440df8b588557094413ec62703c9098632a8019042b0b1464741bf84b206fc5c4420984b231844838cc2837f0d2c1e2890682d7296c4f5899914ea19d411692188253189c44f840c8227044c490848d00f1044e0898d63054e0ab42468d7c8227365c2468a3a80f335ac70282ab1b2d00f6327868a803b007401f8019007a007403c80190bb615f203cc01d0dea304c009875f01d23bda027c407037d00f60b58078803b0074089837d002600644648b4507122d941c18b2306ea04a40278a3513a2055c62f80e900ce09f45e688050f66487c092803d00ae489c77b403d80321eec0b4803d0db61faa0fbc013030714a42898aa6809f006400988c902262d1411b804e8227004c62f80e9058a22f477b404f8026274400c88c90b122d540ab806704fa013c32c83f5100a1ecc90f812518aa14a4289903d0b7a2d82027c0131ae9007600c8013119200745a2823713a2019c7ee88050f66098200ec1011912044c0928013003a2c8c1628c5f0032232403381f7073e0cdc6468b652322235c0c1804f0f6a27447a9887d08c20b7458041f7802600745918c5f003207da089c013003a2c8c62f8019022607de25e8129931e4642089c013003a2c8c162801911920e7c64683352322044c64488d682272d94027821513a216e43708fb6803b004c5aa801d01760b14089812502520cd484a4129803a004c5aa80bb022604947218019191a22c41628c5f099e0a7409282f71a02004c074856705e623ec23d83071afe488c7364113803a0bdc680801316aa317c09482eb0032493464688b101760bdc125841f0076241c08989d503ee46445064129841200740098b55058a0cd484b401d85ee092c20f8c5f0032004c09482c5020203f46808c8d18960adc42d82f71a0203f4162801d08660bae6e584811ba500763bf82f70496107c00c801313aa0fe400e8478856f46446e78df3066a235c027427d8a2614a45b342618b0a4302113c24118c502562129057056e2e6436782cd012a0d8c20441c599fa348c1548d1682630bac6d440ed805200cc68340ad9bd6)))) (q (q (q (ReplayFast.packedGroup 6 0x213c8d5402b86d200ac01e83750032004c4ca8a5714aa08e4123402b803210cc01e8013073e2914015899514aa163c29480ac81bb006400989951486295411c8a32807b00640a282c5007a105406e8221199e32340764145886605140768b310681051601e8433028901e66cb8079054e0ab46be41458202051401f8112828b040400c88b1191a04ac00980211e9e227c089413f805a1e3209ec50711b2142a091c50507f2045435e4107836e246c7d486bb0a76245a016c787007e00b47a78076805b00b40c18f111e2a03542428f0080eb0ed403a402d805a004c01f869922ee2532016ccad0cc2004c3468b3102563c547888d91005a155c78b8c890c3238b4017810720463b1438f8c2f03ba01d415a8634820f004c6a5402d9e2a004c3468cc9166207e422689e914ba322434d86991cca38b418e86370c3a00b43e687890b1a1922016ce2d166236441b6802d19921e1c5d587210c0e3c5c17b83011d8a152c2b081910e26065a081c58d03d9014e124843d0e9e09dc132814502560924029813d020e040c00783bb03aa3f02083c1450d8a014a081c0070791014e12482770246014c1248277020e040c08391210279041e029801902be04fc083415f849209dc8e1820d0336083c2568b05027904fe0298249087a1d3c13b81430a9a04f480d8b0480a7092400c805320f204fc0af826d03c9057e8098106827f41e400c819d041a3e1a029c24904ee014c091c123027a04fc01d804903c904fe8e1820d095a2ab2091c13f0891014e124843d0e9e09dc0958123001e0994492813d0f5e014c0af83188247092414b80190256084c15485fb0246130c4be82b984a20c72154c297234d084e03b81e4827b09dc14b812d049210f43a78019042615d48b5813d20e600ec4d382a8827b0b44011917d202625f45de8f111b4e0ab409e426d829209b2154c7c70f563d82132caad0427058c064857c836f234c8e14191836e14320bdc17b20b9062e7d48265069505860fc8cf113e5024e049878e826f058460e409189a6415c0488b5905760f2c1a141338d7a228a071c149028625d400c818b032204cc16e869b0d324124005819303ca189c2ab80491fa6153427481370cc23b742c480e3055205f40c981e50aae00641668fdb07b2253408d417d8032002c469929e81c70b1c071809904260dfa099c19320d204cc26385670cd6006400581e51662189c2a6889f0092050c09b866704a20ae44b4897d063a467453f4133832200644ba8433027e04cc169817c8553062c0c882088147028c2da429393e622bc4f441598c4e47fc09640f986ea116c66e401d9f923b8c07c801d129903e60ac80f91a5e00fc00e800b1f9619f41548293001e005c51191fe855303e469781590cfa00fc00e800b00ea24bc517429381f234bc00e81590cfa00fc00582930a1608440728122852703e406a8d2e82b3056407c8d2f003a0a4c23a8f4f0a010a4e07c8d2f1f960a4c710801d1dc6361c1608e7905520bd2160c0f91a5e3f2c0ac801d00160b0402c80750b3a470c12a865508f1056600e897d1dc500767e4815d1cf203e469781011b0e3f2c1498e2101d23b8c8ff8787099e3b7c0ac84fb003911d67e58474885f10bc4d045cd8482050c41d45c382c644220efc1df03f1143e080850e8b4707e45168200836b06d424f42318c4e127c22e823119990c466a88a891ec90a6614c8a9f0b8e2ad20e0c2f703820c42245c973199a25da113cb53007e01641138979091601d2195c32b18a1116e18a845a83db07b42d1427b86220d4413d8a768b8319ac26385670f2d16ee6048c008ab3171c571446f848a11ba2a1ca012029131632080630a4512fe2748627113e474c271443f83660d0a167ccf513f509e6121911f025609e416781f8841b083421f44bb93d629144a28a7514f22094539448784920584432401b8032006c1d240c98032002c0b180c92036066c02c857501ed0fbe1f7875488c315641e3892681e71dcc079440999f6368c2438d02878716042c68b5686ef004c0058a2286c324fc2e585bf13090c26512836109750ae625f8fe082330c2425d801705720462191c58d16910ae615c829c86130aec86d42f58a561182135c8c51126291402d8a4b06ee291a12fc2f504d506b677a8e2306123a820aac409035a2fd4009800b204619840ba816b0ca6031432a86ef16521df436d8a2502aa27c407f812c82ab1b6c02186ed0dd2407419185430dde2ca41e18ba302aa131424f8b3104bd13169438fa90a0a0bcc2ff4409835a004c005902302d6194c312855117ea1bb437586e90026002c1a584ca8647174485e41ad8efa05ac38984d30c4a19b427b80130646002c36884c5007232ec20484a30cf2065407f90730ab645ac3a181ac898b05ac3be871309a60794191c625098905ae598877d0026002c191871d02d607920e0c1c109b916d605289e885e3037417892a48b67090c16445ad88be435223fc4730a0612b2237c1b1080607d20eec703184222da0ecc03903ba3e1a0afc01900160014007815f03b23f0211ac44308dd06160358235109621343d9879f030a081c03643c980723902185c163048211fc1e480c8860f0c2c2d68463060e125a2d6c3090f791696112842d19991096212903e894710942514093884a024a0bcc42502f1078e21281e280d3) (ReplayFast.packedGroup 6 0x50c1c98241110600641d0837510e616e407889870b7a260c097c1b30b8503c61ba8fdd10021fdc40487a110e616e41ed83a10032050c033839d095203c404e8c53025e032c16a836b0cfe0a3416190cb23050b0e0658205111e0b0a191c241003216042c68323047e26047ee84a91012032c42783430366286c5b441998286090400c800b1076066448483c30b0216341918bef16d90b8e1d081430482006400582e310760664484851f07850b8e0a1824100320d84171801912990b8e1c9839d07c501560a1824100322c142e6836100aa0f8c4ae4055960a173403381630482006402a858d15e2258c58682e3213a429c2de80cb087e2c221bbcda10b410d8626b81d923150d3e4b8803c847f08fc11e896e857b0af402f852286330ff42e243178cfa0dda04ac65501290bf600c82fc80e315b4038430f8202128a184c02b069d0c060158cba818f0da40634129802604a2143c5b9050d0bf610884e685bb10244c642d3820203fa15ac413056a103a160c575002200e48b58f87132239fa15ac3bd06990ace17f83171b610a2629587551f2a0a22154c463092e0bf418341738022189c01f8a5d02e639fa14ec9a322fa18f4048427786c214b43c9426d801625f425c914304da17e422b84f904ee1d645e385af153a113a13bc4b91f1242ac10c92b684db14fc48b87e5098e1caa118c1d70b7207dc25c90ad11fa107c8a186850a7210b4166802b025907f600c83aa83af075c00980de83db12d494b41d78a56147c4a5413b885a04b2053c89508b607b46b640a392722592036c2930146029c4ab403d94ae00f42498abb13f204ec55b801312a601b40d2c1a517920814662884882772aec01e89f914ae14a4118403d83ae2adc00989530a56075c55b801312a604ec01e8a99047e295c55d865907ea2024453909d0f422a8c2de8ab3025a18bc13641d7807a1a3416a803d1532295c00c827715760fd47e19216807b00f433581d7027626fa0ebc03d15460f5c2018a8d15761c9c3b685c7210a222c42780bd12a6006413b89ab047209aa05ec23d0a4e430a01ec03d00db09dc250403d94ae01b455b801302761e044a989bf058e1d2c930823d15760f5c5328a8d14ee0a3c01e809d017a457c02191050f3a1fdc65983b2807b01b455b813b137e0f5c3c0874b151a498412282c714ca17540098953047a2aec01e81d703e500f63938a57034606cc8798ab3007a1ff2036cabb048a07f453282c512a608f403682a9193a295c0d8829c855308f452b88e3013a02f405a88710a3a2aa4073905106860a7654681b307d22f8c559406d83fa299416289530eee26ac036809d0c1d01b60fe8a65058a254c346829d0d2242a41eb806c853b09142dc85bd156606cc28d8a31044107f652b8bd710f22a3443381b10806213c0fe8953003220ac4d585b904724a020fec67503fa106404e85b9159d09de0098529156d09b60338fb1155104ee1ba801312a604ec551852704da2a645f78aba84db004c4a9813b1546149c11e82c714ae299405291050f3e213455d826b8eda483209dc01312a609ac1ba89ab002646cc4a9852b02762aea0ebc14d0026254c13585d5048a075c3c08a8d048a295c21e83a9058e0acc5329191051e3a048e7829084d7295c4718143121209ac1eb849518d62a341ed83e1153215a453b426b91c6242412081430baa03a452b890f033615d41358a990f021f8c219846f090e0b1c53b8d01092a00b4546829d078a0bbc5418e6f14c909ae4718909028609040cd8375121e019c295877b11de485c8538aa9155a032c95687110c7501b67e18a03234a21343cf8a3f00d6183c036809d040e2af40928a5703f202942ea88e884cb26a4035895084bf0eec03b423187fe08cc2e588690e8e467a112c29d097a001c0078077241d075e0eb80130443145422942138fda108a0f8c6ef0db613420c5c9170156062a0e2c12d01aa122a0b0c44d03f20c744f4406f83f201ba025c159220e0714313804b137a19ac0098213087208844b981c50c4e26f47e9866b02c2123c0f88ae5134a4a7a110c31d149905860e28221220e189c02589bd1fa647fc335869902c2151456f92a70bad05860b084990809088631391d28427441c0e2862708ba00144de8fd323fe19ac8e982cd0d36004c2718cf306d61a2410c848f08e20f4c2d58482838b441c313845d000a19ac8e984e319e6189c335868d124647fc7e98c6f08661e441eb804b137a004c109833506d610bc284821922760d1c11881c504bd084e864836a83db0bfc6af403788b6079a018c031006e00bc6cd40978dd619ea018c0311c7100864fa8021012e3ea20eec0e50a06089423941ad803200ac33c41978132104c01640f981f206b20afc2f706122b3204bc097068505163778548815f337c057874281db163c0a280ed02be00ac00e415f828a1db40c28942828b03b40a2815f0b1e03744a1415f858a250a0a2c0ed0eda163c035852b19b2183c4148847109a02744f487f70f3e01b41028207157a049417e830f1c8646bc52440ed8eda0bdc076826b030903b617b826b0b1e1fec4f480ed0a521fba076c19707e2310463985c7028a16f4076815e832f2bbc0098958830b163c295818519b1057e583801312bd03b647a826101da25820a2caf90026256a076c62f12b902b605e804c807b)) (q (ReplayFast.packedGroup 6 0x5454b8401170229d416283f313ee08b455c824b22ca0c640c3820303462ac404e8733086610dc5c6819f007a034c32f87fb10960de43d98a8102fe1bbc1b88067241d034e1f985851d65033e00a8a97058a298c55c808913ee0ffc1f9822d15161c9c88087fd0fee213c4428433086e1db42e587690b361cf42c2803d0d7e49f455540898cd6006400a8a97019e101c1eb8ab907e6238411c81ff01123154558858f0841033e55c8015152e092c1f980cd13aa29541628a63019e19ac0698a8b044a0fa41478e73054a2bf2069c5d5159d033e00a8a97019a0b1453183f313aa00f42c8823914aa09cc3a68ab9017602c405b80fb1542007c2f084d9108e2a2c3f08c1b051a44e44ed8aa6819b00540158a96802b033c00a9235207a033490b40d1875a0072066c01513ee16fc1188ab0802b19ac55c82430176175400a83d707be40a45454015802a0fcc2c980cc819f0fcc2c88015802a00f2066c8e1207a485c2de80df04c22ac200ac3f315721dbc11b8a55002a1964096880901fa213c59487710b1e037c0c187691f1216f4558401587e6163c21380190cf20dd47ee80151012037c289884f154e270c4fb865f1571032e002800f04fe1522051c0d101e5026e187916a812f197444c408f8a5614a44984089807601dc0f18b90810f24bc82181e3171101b6264844b013101ae81e9039168e1a4c5a7405f852601b4051403783ce00dc6434043860e0aa418a82b2808319ac0aa8542803f171c07789550b92133c2dc829916c606cc293801f1922091453c8041028622cc44b846f0086084c5d680b2808303bc2dc85c9099e0a6400f81b3048a017c2878245025a010422981f480bf09140d9851b03e60534110401f92aa149c54d907b1572017c043801f00d626b416d8591228200f41d288be803f26b40a7801f05b6164429c803d0db61572043c9ad15360dd41c4838309de00f40f88a78803f26b4043837507120e0c00f803c810f2554035c23d0ef6487202fc89707ae48240978aaf1166160c0aa803c804b017c012806b0a4e149406c8942804b16e40128a4b0b764272012c0871286017c4f48a59004a29141fe806b0eda08548b7402593d229645e4884d0f3e21247f9884b0fe21db4043894300be231c2e78a4d037e45bc0e789bb040a081c06780d1019a00945248067039610042fa92b1024a291c16b8089132a05dc093835906ae1b941274089873a0672043c05f13d208cc0098a5514b20b145218675146e01ae2e78a4c80bf294c4f48a5900be023c52887250eda069c11985b90a5616042f389b91096213442984a710721e7c4058bcd149601ac4ca808701ea019c0448fdb148d021e10380d101a6290c5278ca108be15bc86a86e1148e016c01e406b84661db429585e71092215c42587b30b02183c0ab806b02fe070c82c405f811e294411985b912860adc0438585148e1da4429880b179a017a047c5b9011e250c04b82b680bf017c5254097802629543b685290ee2163c429880b179a292c16280dc811f1c943b6808f01a2034c5218a4f0a12129c295872e811f03a43b682330a56179c426909b00ce214c4058bcd1496211c41e8a190a621db4119808f0d3a00f4124883b024a05240e68a44811f250c94283e7132a0dd40c2408982b6106c119876909ca212c06880d31072290c527926d21a9021e0ad86e70aca106c39282330026006452a8c2907161da417584e5149e212c33880cb107216b4285405f8026295407482b7058a290c20e867500be00f43bf872500320e6413983d7022230a496286bf1c99017e11c85910b360bac42386e10dc620f45288a4701362862020c143029e017c02083ad02aa0b52020c05f03d207ac0a7812b03aa050c020882b04f202c429989050749017e0f481e103d6447c0a7812b03aa050c020850f00be021c832808913ea2444179894d011e26642c78d48811f229404687c510b502367b18e4f06363c42043c05f03c207540a1814f03d204ac020812506ea0d0c0a98087075205b4482836306ce05a41af8477016a023c832808d012e4644182409790c24a7c4b9408d914a464401e89990ee61ce2043cb3103d21dfc47c81e103aa0d0c02f8143010e498c86e408783d21dfc0f081d50686017c095804105e619bc0f581e902563e643ea813d08c22b1c85e405f83c207540a181e903d6447c0a7812b0082153c0cc8343036223e43bf86d10dae1c4c7bf808712da0bcc02f80f1012e11ea043c12b001e023c04690dd0b6225a404385771fae404423841b182560ea448280b50a8506662ab81e103aa050c28781e902560224179847c81e304ac2b54055873a00640cc89490332050c12080f1231602740d8805507260e841ce8375007a1dcc295875501e60fbc42580cb107221dc2568a7d184a122418f41998286090407884d70b7201541ba892c81e301541c9839d06ea00640788015134e253406b825c81e303c402a8393073a0dd40cc8a7d0032252437180670ee64694616884b091220e42e6831e833303c402a8393073a00644a487730512138453080d7152503c61d0803c80ab0e4c1d0839d06ea050c120801900aa0b8c0cc8067031a0d84191858d047e03c459b88731fba16e4404812f109e2cfc8d58b3c81e300641ce83a1047e03c44b78b5107d21c9c05e85190baa04bc5f18b4a81e3) (ReplayFast.packedGroup 6 0x4c00d8061017602c412180b703b63fbc16682bd0d91018600d84a5166200ac03084128037015401580190cf205740098be905921b24108824300360c84031806b8376103a031c02b003219e4164821100aa004c0ae86c900360ce4121822b241e2fa41eb80630b7219ac6e688b90eae1c8c93c806b0faa4882031c02b003219e4164821100aa004c0ae86c90036018619b82e480ab00ac00c867902ba1d6402a806117d23732030c02b00aa006433c85b280ab004c89a875f0056103c02a82cd057e0dcc0fe8fe50da50156015875902ba373200bd17d02ba1a2403182b105b2017417885090cd613c45f4806d1a65000600b9019001231bc50080190002005c002800b2192015424f929f04aa4a5c10d405598de03141b48375001616ec0df880d0c4e012c12a8b9b23a6007c1a38dcd00ca175c2d140098cc619840008017000a006400585bb0d361a6486481e504aa4a7c4a6800917b60dac026840f07820edc258404d9a6e3c5424e822e80130064005848302de352483683a115590006002804d00c2005c0da805506d21a6c34c802307d60004313845d09060024039815e80c3005c80c80190482002c03089090685018600b90c8809b0da41208017000a013433082cd0d3201f48648241095a018411a407d843206bc08f8bdb098a09540564061a53e0d0c27684f116a5013600282cd18de01340308fce809b090428486531ef6110c23f4041966213cc3f381f2802f005c0f24005800a064c0f28005002f154c0714005809a0e740028f9d058e10cc3c0839704920064005804100fa32fc864883b001e005c34c8317038229ba03ec24907460e5c1ce8433000a3e7402f807d058e1e0400c85751f0e235c10c869903823ed202fc0a3148a137428881fb160a370c06a883a80830e740028f9d08660e5c12480190082028c522845d09ba17f40b285a88083026c03e839d000a3e7416384330f020e8c12480190d32022c86481c11f6a29dc02f8040811710cc045409b80fa0e740028f9d08660e5c124820f091e3f3c1bb84dd148a022e656809c80fb0e740028f9d058e10cc1cb8249003201f406282fd017e1374000407d873a00147ce82c708660e5c1248019014a026c1118a9d011601f441d83170416137453740a58032002c43880b51f9e07640618562800b10cc1ce8397000a0da40c98039007e027402680a386fa2912026c3a3073a013204ec2c7013901363c0804c813b0da41ee8112808325140518a5a800b00140208045028e1e041ce83a3009a13dc2b1404d8d321582020c005073a01042198019000a03140229065028e0e5c1ce837d000100161b48147009a1164124883b058e0e5c0028009000e10cc3c0839d0746006434c91730a8609546378a25023611cc2454089807e297a03cc97d2322169a039c33903de150a01ac655058e10547df815507321b3c21c843300f21df40098209053e0a8410b90dd002e01cc40a92930dda465c1e887590dae15fc2b980211a66154401a858f115100d64958989006a26b203cc2cb05f229a2023c015008e004c03d8452808f005412288f9137e0b1c0aa8079008e0a442aa877d0d3243fc32a87d507b22fca03cc01502aa412400a801300f60084033c31d064a126c03c4021932a29140768a58802b00544a88ab90042295401ac52b0111008601a803d157200544a88a5500422a5c11d8809109e16348d4402195721db400a89510042033c01089f7048a019c0a78035007a0e747428aab0b060072010c375004203344d44021802a019c4fb837505a249843a8874f080e0274122814f14aa00d401e8ab912a223842c88381150217d40658a8b0e4e0fa41b680bd02ee2a841f785d512fa052c09c8cd1004102760338a5513ee00544a8809d014a24f455040cd802a254401a803d0b1a2ae43b691a5108e1fdc425883900ce27dc16892610e9e101c122814f14aa3a1444b8aab1562033454090d521ae117c8be8aa6819b17d48688a8b05ae0fa47ec406793ee00d401e8a7500ce03341c3837b13522a040a18486819b2ae43b6801512a20334067c185135103360338a55157229d41fd89f7006a00f400a8951028603345588725017a2a842ea848708de2a041f28a8a819b00d401e8ab914ea1b0c4fb801512a208f40d985d10b862aac4d38ae680cf295455c8a7507f600d401e86c313ee00544a88a9700ce0e1425b88a7135232c45558aa1156217540974067806a00f454b83890b2205c4068403595721db400a8951047a29540338aa112ee007c052826b0112212442989f70fbe215c4058035055e416411d9085051a2ac454b87d9151502262e581a480cf295455c801512a208f40338089156200d44d38be2806b2ae41fd8035181d022603384c714aa00544a8823d11c22f3c4f0858b15560224553897d019a1e7c8938fb1013a22cc13240cd957200544a8823d109a201c2f4823b0b0a2a5c38e83a3135102260d985d511c20aaa033ca5515721db400a8951047a27dc22285cb196a45b48668ab1154e451c5454015811227dc55c8015152e0fcc52a83ff00ce1db406689d5007a0b145c685910b36298c53a884b108e1ecc43b87f722022a2c2fa8a81174a338c1c0908a80cf295404489f7157219ac2e58089019e2ae44fb83ff00ce3fcc42483f3011227dc1168ab90b1e1da2033c0190112))) (q (q (ReplayFast.packedGroup 6 0x3ac44ee8de507ae0684018862513d2112401a8f35137e3cbc142403383ca0da471c80011da20c3479c82a70f521f2c7d387db07ae04ac080803908ca3cb44f390171d620ebc4ee8de5009a00cc79b8041099e02d41ad85950b2e3ccc9008c950df202ba020c62507ae04ac000866b18de02144df90f50ab213fa019c3691c720a9c0008ed1061a3ce43d487cb0fb6119479689e71d62405c1d789dd00660102026c9e920ee071c79b40339bca0da471c86070fa6099c1898033095e3cd2023cf2f1e6901062a38f32806b09443358e89099e2a42015c71d069d00a61988966804f041c0db913901020a6c23c40258a8e15ea010c351069a1004900401f8e3a25c401b8a76802f19548118250801f0cac8e1811c800f003c003807680130004096400581ca03841734001802e000416a8433087210ec004809506d200ac002807b04a6208402b830106120e5c18e805f01821502004c001002e001400482d105aa10cc21c8369005601ec184830103260e5c02f891d11e6394c78a82a7055a3a546d582bb05810026000801705aa0014184847a800b0014000866a800b00140f284f309ea00041b4802b002e0b5421983111a92120c51582dd055a072414389e90b1e050c4ca4005802e000400a845f001200140f284e90002005c851400983ca000400b802b05aa10cc1b4862709ea0ae2002c943149e1ddc3474001801200ac00280010d360da400b800b06ea00840aa839f072a00947af8e4f0fde369c00f82ad004e3c44330866324963b72012c0090042031c002802b004a009c00f8d51093a3d92013c0090042031c02581e4804b0024010869b002e002c0c04021801200ac002800106d20084012843307223f0c01e8a39043a007c17b8f611c9e3d8c2cc86ff009606ac27a88de804b00ac002803d0042087400f800905ee00041b4801706ea19e418183ab06a647942488fc31c9e353c7b1859900521cdc27a8a390e76369c190833701423ad41378dea8043000400b807b001200ac19c800106d2005c7e18e4f1a9e3c440f2869d1662237a004c02b0d32000434d8369002e01ec00483ad1f8610cc6a7927b0ac20232004c017000200ac34c869b06d2002c0aa8021004a23fc46183a5058e0022012c021002e000403d855703c900860aa8017000201ec01580050d321a6c1b4800b004a14f4328802113c2009c2198335121a492c20583bd2019009e0fc831d006a0264026402591fe230c1d2806f03f200d2004c68d059a0e6402083d9006a046a002c699000a005c000855300110016000801700f609f400b8001000a1a6c0058025004e13cc0044041873e011a013ca0118de14d433686ed0ca60d2c2364025802e000403d80050d36009429a86ed10b63522012c4f3004500160028001002e002c03d80250c4e13cc2a28255140231bc7d7834b08da46446a44025802e0004004c07b03c9001600280090ca207943139060801300ac00083ab058e1a6c0548369000a0ccc013843307520bdc00b8009031200946a78f611c9e37ac7358f5d0c3a09341318051088e04343e581e50f0a1a74598807f11ad00960008fc280133f0c6a440058002005c03d40018d3601543318661099e00040ca818d0326005c0088575000a0da4015800b06ea0b3434c80090ec60edc0b789df00c6024406a82290b3e0cbc34b8547004a057c48e40258b7200941eb859912660b3c0324025863a0092004c02b0d32001416680550cc6198400081950326005c008857506d2002c00480231662332452e878702e6140401f804120ae2d641dd82a306fe06f487b82f70a42423408189ca8013000462f81dd00ba018404b800880c71d8c0b789df04520f1c0a0881280c301640754055800232b402a8c6f0995015633e8001195a005c2ba8005059a1a6c011850901ce4a8c21281bd00e2303406b402b80aa075c00b802b00f613a40f2402b805600040c68017002215d40eb805509da038c274800b1582018425c833b10b101860eb802b00aa13b407184f100c2005c00084e90aea182419c9095064e156c0028661099a14e49588c5f065204fa030c06103ae0154274802b09da038c000818d032a005c2ba800500160e9c3be8ac104ba0a744a64061805600040eb805509da038c274866313360e6c8814055802e1d4c0318509066a00ac0eb86611ce201841b4805480c7005c4a640618056005c03d8005111a2532020c005032606540aa83a109f201040cb4009884a0022015c017134d006e1368276802f005c009815d00560184364866b117213cc93c8022802f00ac00c867900c2004c0ae86c900ce0eac1b282cd00c649e400d82e1097e005a031c01302ba00ac03086c9059a006403383ab04fe0a04031801b0cf201b41ba918f22b210ac5048247144101b61ae812b02ba004c5fd83cd079e41140dc8f430cd6189c05c88ac80cf019c031801302ba00ac03086c90036006433c83951f1601b433584c704d201cc26483d31e0e2fa2039c85b085501b600980610faa030429e40678032018c009815d00560184364801b0cf20264033889f17b6120a033c0991a65018e01582cd01b6006433c82751201018601582cd01b6006433c801300c209d433540618056335c338801b06d2006433c815d00260dd48c7866b00aa00546ba8431149501561a084f500cd006e02a802b02ba) (ReplayFast.packedGroup 6 0x18ec2db855b0616175a017c001068a470c34d8699096a1894096801309c6134c8e9857507ee0dac21a840101921cd48338c5e801b04b402c8641194a003481a401b800204b406a8571003611ac2338c6f0002004c00583e7191215d416980c901ee0924120802f0a8e1bc2017c001056a138a00eccf50081006e00085710026002c1f3812d191215d40648059182603dc108824904824a7c20784130d5e07441b54005a026227c31390b3098e25f4855866b08b2159c005896902ce13cc002801b05ea0944598801d0402155c9168026800b2cc444f800b0c4e19ac85984f312fa00147d4401d8c4e227c2b3866b09e60074017845912fa04842ae402f8016012408a896912f900760178029003a189c0008fd309d200cc29783ed02fa02240964033805200bc0a4800107cd00be014862708a2004c7e9802b09d200da014c029005e13a40098001004e0d3400e801f07da4a7c8e183e6805f0004013834d0096147c00f4029913e0004013834d003a189c47387f90cd6159c12884cf09e613d4014840d01d22c8c03789e303a629e42de8a72805319ac27a84f30c4e09443fc889f0002009c1a6801d005200bc297806f03a600cc12281f3148a083433584f50c4e094427981311382163c4ce40338cd613cc44f86270ff20004013834d09ea094400e852f00de074c25d402f9766136c0b040298cd613d4279862704a242cc44f8001004e0d3400e8fa904320b9c0dd84110a5e0582013c255004e1a6c34c84b50026002c2a880010052198431d90230156152c096807514ba366432187570b5e11040b88aad005e25ec5bd848116bd00be2148f60805300040ac40278a96009c2a8802f0bba0b54000809f0c4e002c44f85670cd6116401484c704a22cc400e8437086a2b84019851713ae1bec6088078806708341f3402f8c4e227c2a5802700161b6c368818b003a227c313825100162cc4000866b098e11647eb836f0e89009e0ae801901d21544598801d0002152c013809f0db61b5444f80c111ce19ac09484cf0b5e00cc01781ff16a6089c7fc818323224912019c019000204b41258c8d008e22c4027402f898e0f5c0ae8019166201ac10b8be90306304c2bc9191133a0efa013c55102ba2cc4313889f004e04ac2b38161081a2c8a013c89f0aa2152c59886270bba239c3358567098e42cc01c8459081a0b14476802f14dd00763138001003a009c44f8033016600de4738567081a07da019c00b0002009c02182f7003a152c44f86270bba159c0c5897d0165009e2ab80011d4a0bdc2a68049003a189c2288b311fa600ac2748009030601447a785090016021c0138122803b004c0058001003a01542ab90230166198432980130002071200ec0130002010c01b85530a9a016c07c84cf09d213d4053801d08b6011417f8e631cae392c354810f0b2e020c01985371062207425984fd1c8e126c03a8d1c8067392c26784fb0966207c3c5887e803b0004752804305ee004c01b805b09d2105c33086990c4e01747d48e710432087c01980130016104448c817d0676007202ec0010026253401b4033800200cc021405b8002010c2a980f91d4a012c37b84df014d015634d869905ee1582022c0451c29014636982e0808b383c02e805f0cd6383c02a805b0026002c000848d1c16189c02580511abe2e740aa8551008a05d42a282ed026625fa02dc05b1c1e017e279805580aa384a02ec48d1c15016e705848d1c1d01562ef8e1080a3095470684d51c1d013645c8c12808f00fc12f40419266393a00ed191003900e60ef8412806b191c01e40338286114401583e7025a06a40fb402b802e155c000802a806304040bc402f82ce11a200bcf3900023b4401c803d005e3a24000825900623cec3128016806300040a8402f800200c438e80310dfa000476883691c7200bc77c828d0066153c1a28f330aaa1b44594901d006a0104758825b0656016c377806917ea1702020c2d705f62ecc16f84270fd21fcc1c64035805e3be41a285551e6e153c799862500023b4414683691c720d4c7bf8eb117660bec1aa84371cce0ccc1418257126a07b494c8f2d08aa165c09a8b2703d22852019c02f1df2000476883691c720cfc6f280351d620cb40208353232e0424019404180023b4479c83691c72379430387d10fea0c4c01886fd008e0e3a01acde50216000476883691c720cfc019c17b1e6900c601e80011da200e479c402f805e366c0188f3b00023b441b48e39061a0a9c1eb89410066133c335801302d62c3453b873706a20f5479b403386d238e40008ed1061a3ce415387a90fa221540188941005e366c79d803309ee130479b40338cd605ac57d402f80660da471c80311e76045c3e987990f963e9c01782a70cd629542678929182a3cdc2768f2d083219cc5f2403386d238e40188f3b022e1f343c487d110aa1f2c3ed862100023b4418682a70d1a1a6c79c8941004619242f886310be618dc810813b0d8e399c93e83df0e822bc2018c0011da20da471c830d054e3ce419f87a90f961f343ed87890066366c01a90210be200c4346864900731c1c79a403186d238e415380331b3600d40008ed1061a3ce43d487cb0fb6408432582951e5a00c43e987990c4a199450884cf12523cda01ac0331b360da471c82a700023b441868f390f521f4c3cc83af0762)) (q (ReplayFast.packedGroup 5 0x326c41683bb005e0042006c01b0056001400185670826104400c85dd086e10d46448001002e005453b80f9001a04dc64d83bd001e066c1a182e9006200ec01481830261006e00184c7001213b400e8036802f00ac0028003098e159c20984110032177421a8c890012000443189e9002e13cc2768037003e142409b800f218a30ac0114019886a000c000871d11da1e6c5e9800f0b0e0864420801a802f000c52a83d70002177400a8019161a10643a38b84800b000c00b8027006a052400b8003004e00d40108025000a157a010c0250292004c010402782e2001a012c003002e060c2638567004a0076284801a802f0bdc0158c890012133c000801d002e25c200ec2f70056322400484cf0072005e1968345004e007400b403980021c7401e40138006121c0094021800632240008021002500ae00180130002014c0154037801213cc26540158e020cf47ba87051edd00463db81908017002c0088014800b004400240358022023a019c00b036d00be0058092805b002c7a1402b80220f9a014c00b13e9009600592968037004416840198022258a005c0110015001e003807a802b175485880ff121d004e16a8011800204b4003c1ad002200540038019249a0404009871d165219ac2e084c70099005601180078032041407e80070022404c01f875b028a00542ab86db05de009a00ac71d002300440098529002900460088019006a3f0c7b0401180260052002c003000900361dc8fbd07720462004c66b00070024009894d0006333412a80228013004400080130016000c0118627001247fc330902308a200ac809802919922cc43c3803f0d321a6c52e84ab001a18ec6cc84411eee1574916802d1396014c08140118002004c001802300123324598883f07cd003600586f318ce1dd2001c003002600040968c8907ce41cc1148011052e00ec224800d117e09ec3128711202a0d2400d91410d56402c31e8aca8037004c0018001025a0f9c14b800d045241cc01d8449117e322413d91c30aea035400d86030ca64a7c609401b8c4a058c009800b0ec619b419780250d2d0036000801307ce04b4839803b238600445ec80d518be10b463785a51f1213b442c40038026000409680d5000600342ba89b120e50036006869b000204b402c801307ce41cc01d91c3253e11c462f87570036406a006c00100261d040968641206a002c1f38c0d0019000e34d8699000204b402c8013001600bc1388641194a13ac00181ed0a1227fa017c001025a00bc5ff8bf4805f000400983e70d321a6c2b083450c4a48b425a8001025a035402c8013001634ec8e1820d005e18f40c486fb03da) (q (ReplayFast.packedGroup 2 0x104c208843500321774008800f001a060c00f400d8056001420984350006159c0008011001e003400d84110032177464480091086289c00f40118056001400185670826104421a8001002600ec00880330516063c02b802c8023003400d802b000a000c2b38413082200642ee8435191200040c1801f12e2) (ReplayFast.packedGroup 1 0x204b4003802b001200040018143041a002a001c0050006159c0158c890002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30147 : (runProg 6 (evenMask 217) (s30147,get4 s30147 0) p30147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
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
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h36 h48 h84 h86 h88 h104 h106 h108 h116 h118 h126
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30147 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z728 15),(R Z5076 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1527,(R Z6216 u108 108),Z1527,Z1527⟩,⟨(R u113 Z2529 113),(R Z7197 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z961,(R (R Z5244 u20 20) u84 84),Z961,Z961⟩,⟨(R u36 Z1824 36),Z6518,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u127 Z2846 127),(R Z7439 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4428,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1293,(R Z5394 u86 86),Z1293,Z1293⟩,⟨(R Z2002 u47 47),Z6727,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3085,(R Z7698 u104 104),Z3085,Z3085⟩⟩,⟨⟨Z588,Z4892,Z588,Z588⟩,⟨Z1404,Z5992,Z1404,Z1404⟩,⟨(R u48 (R u36 Z2247 36) 48),Z6971,(R u48 (R u36 Z2247 36) 48),(R u48 (R u36 Z2247 36) 48)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z752 79),Z5136,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6266 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),(R Z7233 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z261,Z4008,Z261,Z261⟩,⟨(R Z1072 u86 86),(R (R Z5282 u20 20) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u36 Z1840 36),Z6566,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u49 Z2920 49),Z7574,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4552 u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1315,Z5556,Z1315,Z1315⟩,⟨(R u36 Z2042 36),Z6783,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7727 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4928 u20 20) u84 84),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1436,Z6038,Z1436,Z1436⟩,⟨Z2328,(R Z7004 u108 108),Z2328,Z2328⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z785 79),(R Z5192 u126 126),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6316,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),(R Z7258 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z295,Z4170,Z295,Z295⟩,⟨Z1171,(R Z5315 u86 86),Z1171,Z1171⟩,⟨Z1906,Z6626,Z1906,Z1906⟩,⟨Z2976,(R Z7627 u116 116),Z2976,Z2976⟩⟩,⟨⟨Z497,(R Z4767 u126 126),Z497,Z497⟩,⟨Z1331,Z5723,Z1331,Z1331⟩,⟨(R u106 Z2116 106),(R Z6841 u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3203 u54 54),(R (R Z7760 u108 108) u116 116),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z671,Z4974,Z671,Z671⟩,⟨Z1482,Z6108,Z1482,Z1482⟩,⟨Z2356,(R Z7100 u104 104),Z2356,Z2356⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3828,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z887 u20 20),(R (R Z5211 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1770 36),Z6452,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u118 Z2782 118),Z7289,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4242 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1260,(R Z5355 u86 86),Z1260,Z1260⟩,⟨Z1942,(R (R Z6678 u108 108) u116 116),Z1942,Z1942⟩,⟨(R u63 Z3024 63),(R Z7667 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4796 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1371,Z5829,Z1371,Z1371⟩,⟨(R u106 Z2187 106),Z6905,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3258 127),(R (R (R Z7824 u104 104) u108 108) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z708,(R Z5046 u126 126),Z708,Z708⟩,⟨Z1505,(R Z6158 u116 116),Z1505,Z1505⟩,⟨(R u48 (R Z2475 u47 47) 48),(R Z7125 u116 116),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z736 15),(R Z5085 u86 86),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1547 u86 86),Z6230,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2533 113),Z7216,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z967 u84 84),(R (R Z5253 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u36 Z1828 36),Z6538,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2852 127),(R Z7446 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z4494,Z406,Z406⟩,⟨Z1297,(R Z5410 u86 86),Z1297,Z1297⟩,⟨(R Z2027 u104 104),(R Z6743 u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3092,(R Z7705 u104 104),Z3092,Z3092⟩⟩,⟨⟨Z593,(R (R Z4904 u20 20) u84 84),Z593,Z593⟩,⟨Z1413,(R Z6004 u104 104),Z1413,Z1413⟩,⟨(R u36 Z2251 36),Z6978,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3683,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z757 79),Z5146,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1627 u24 24),(R Z6276 u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z7238,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨Z268,(R Z4060 u86 86),Z268,Z268⟩,⟨Z1082,(R (R Z5290 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1873,(R Z6576 u104 104),Z1873,Z1873⟩,⟨(R u49 Z2932 49),(R Z7583 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z471,Z4704,Z471,Z471⟩,⟨Z1319,Z5587,Z1319,Z1319⟩,⟨(R u48 (R u36 Z2047 36) 48),Z6818,(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨(R u63 Z3140 63),(R Z7736 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4934 u20 20) u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1444 u84 84),Z6062,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2339,(R Z7018 u104 104),Z2339,Z2339⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z790 79),(R (R (R Z5196 u20 20) u84 84) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6338 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2669 u20 20),(R Z7265 u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4194 u20 20) u84 84),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u88 Z1218 88),(R Z5329 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1920,(R (R Z6636 u104 104) u108 108),Z1920,Z1920⟩,⟨(R Z2988 u42 42),Z7639,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4773 u20 20) u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1335,Z5741,Z1335,Z1335⟩,⟨(R u106 Z2169 106),(R Z6851 u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3241 63),(R (R Z7777 u104 104) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z691,Z5006,Z691,Z691⟩,⟨Z1492,Z6128,Z1492,Z1492⟩,⟨(R u48 Z2363 48),Z7107,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3467⟩⟩,⟨⟨⟨Z152,Z3832,Z152,Z152⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z5223 u20 20) u84 84),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1809,(R Z6466 u104 104),Z1809,Z1809⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z7363 u104 104),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨Z353,(R Z4259 u86 86),Z353,Z353⟩,⟨Z1273,(R Z5364 u86 86),Z1273,Z1273⟩,⟨(R u118 Z1956 118),(R Z6690 u116 116),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u127 Z3045 127),(R Z7672 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4823,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1383,Z5855,Z1383,Z1383⟩,⟨Z2192,Z6913,Z2192,Z2192⟩,⟨(R u63 Z3265 63),(R (R Z7831 u104 104) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z714,(R (R (R Z5057 u20 20) u84 84) u86 86),Z714,Z714⟩,⟨Z1509,Z6174,Z1509,Z1509⟩,⟨(R u48 (R Z2479 u47 47) 48),Z7136,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z744 79),Z5103,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1551 u86 86) u126 126),Z6246,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u113 Z2537 113),(R Z7222 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1038,(R (R Z5259 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u36 Z1832 36),Z6546,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2882 u24 24) u54 54),(R (R Z7469 u104 104) u108 108),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z434 65),Z4524,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1301,Z5438,Z1301,Z1301⟩,⟨Z2034,Z6753,Z2034,Z2034⟩,⟨Z3097,(R (R Z7713 u104 104) u108 108),Z3097,Z3097⟩⟩,⟨⟨Z603,Z4919,Z603,Z603⟩,⟨Z1421,(R Z6012 u108 108),Z1421,Z1421⟩,⟨(R u48 Z2261 48),(R Z6985 u104 104),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3701,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z761 15),Z5166,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1631 u24 24),Z6290,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,Z7244,Z2594,Z2594⟩⟩,⟨⟨Z275,Z4114,Z275,Z275⟩,⟨Z1129,(R (R Z5304 u20 20) u84 84),Z1129,Z1129⟩,⟨Z1891,(R Z6590 u116 116),Z1891,Z1891⟩,⟨(R u113 Z2947 113),(R Z7590 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z485 u42 42),Z4748,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1323,Z5645,Z1323,Z1323⟩,⟨Z2083,(R Z6826 u116 116),Z2083,Z2083⟩,⟨(R u127 Z3165 127),(R Z7745 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4940 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1452,(R Z6082 u108 108),Z1452,Z1452⟩,⟨Z2343,Z7040,Z2343,Z2343⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5202 u20 20) u84 84) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1712,Z6416,Z1712,Z1712⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z7274 u104 104),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4202 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5337 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1925,(R Z6654 u108 108),Z1925,Z1925⟩,⟨(R u106 Z2994 106),(R Z7645 u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z506,(R (R Z4781 u20 20) u84 84),Z506,Z506⟩,⟨Z1340,(R Z5752 u126 126),Z1340,Z1340⟩,⟨(R u106 Z2179 106),(R Z6865 u104 104),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3250 127),(R Z7787 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z696,Z5030,Z696,Z696⟩,⟨Z1496,Z6140,Z1496,Z1496⟩,⟨(R u106 Z2381 106),Z7114,(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3493⟩⟩,⟨⟨⟨Z178,Z3849,Z178,Z178⟩,⟨Z917,(R (R Z5229 u20 20) u84 84),Z917,Z917⟩,⟨(R Z1814 u100 100),Z6490,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2806,(R Z7416 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z376 u24 24),(R Z4271 u86 86),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1285,(R Z5371 u86 86),Z1285,Z1285⟩,⟨(R u118 Z1960 118),Z6713,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u127 Z3056 127),(R Z7681 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z565,(R Z4858 u126 126),Z565,Z565⟩,⟨Z1392,(R Z5868 u126 126),Z1392,Z1392⟩,⟨Z2229,Z6933,Z2229,Z2229⟩,⟨(R u63 Z3269 63),(R Z7845 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z718,(R (R Z5062 u20 20) u84 84),Z718,Z718⟩,⟨Z1513,Z6196,Z1513,Z1513⟩,⟨(R u49 Z2514 49),(R Z7163 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3656,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z748 79),Z5125,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6254,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),Z7227,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3982 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1064,(R (R Z5266 u20 20) u84 84),Z1064,Z1064⟩,⟨(R u36 Z1836 36),Z6554,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R (R Z7480 u108 108) u116 116),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u65 Z446 65),Z4542,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1305,Z5521,Z1305,Z1305⟩,⟨(R u48 Z2038 48),(R Z6759 u108 108),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3119 u116 116),(R Z7718 u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4923 u20 20) u84 84),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1427,Z6026,Z1427,Z1427⟩,⟨(R Z2318 u47 47),Z6992,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z5184,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u88 Z1649 88),Z6306,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2632 113),(R Z7250 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z286,Z4146,Z286,Z286⟩,⟨(R u88 Z1158 88),(R (R (R Z5311 u20 20) u84 84) u126 126),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1899,(R Z6610 u108 108),Z1899,Z1899⟩,⟨(R u113 Z2956 113),(R Z7617 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z491,Z4754,Z491,Z491⟩,⟨Z1327,(R Z5662 u126 126),Z1327,Z1327⟩,⟨(R u106 Z2110 106),(R Z6834 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3198 u54 54),(R (R Z7751 u104 104) u116 116),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4950 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1478,Z6098,Z1478,Z1478⟩,⟨Z2348,(R Z7048 u108 108),Z2348,Z2348⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R (R Z5207 u20 20) u84 84) u86 86) u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z1756 106),Z6436,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2739 113),(R Z7283 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4230 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1236,(R Z5350 u86 86),Z1236,Z1236⟩,⟨Z1931,Z6670,Z1931,Z1931⟩,⟨Z3006,(R Z7655 u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z530 15),(R Z4788 u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1364,Z5809,Z1364,Z1364⟩,⟨(R (R u106 Z2183 106) u108 108),Z6889,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3254 127),(R (R Z7800 u104 104) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z704,(R Z5035 u126 126),Z704,Z704⟩,⟨Z1501,(R Z6150 u108 108),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7119,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3500⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3861,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z939 u20 20),(R (R (R Z5234 u20 20) u84 84) u126 126),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u36 Z1820 36),Z6500,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u127 Z2834 127),(R Z7429 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z380,(R Z4308 u86 86),Z380,Z380⟩,⟨Z1289,(R Z5387 u86 86),Z1289,Z1289⟩,⟨(R Z1972 u104 104),Z6721,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z3063 127),(R Z7690 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z580,Z4877,Z580,Z580⟩,⟨Z1397,Z5962,Z1397,Z1397⟩,⟨(R Z2237 u108 108),(R Z6941 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3273 63)⟩,⟨⟨Z722,(R (R Z5071 u20 20) u84 84),Z722,Z722⟩,⟨Z1517,(R Z6208 u104 104),Z1517,Z1517⟩,⟨(R u113 Z2525 113),Z7169,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z731 15),(R Z5077 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1529,Z6218,Z1529,Z1529⟩,⟨(R u113 Z2530 113),Z7198,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3868,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z964 u84 84),(R (R Z5245 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u36 Z1825 36),Z6530,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2847 127),Z7440,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4470,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1294,(R (R Z5396 u86 86) u126 126),Z1294,Z1294⟩,⟨Z2016,(R Z6728 u116 116),Z2016,Z2016⟩,⟨Z3086,(R Z7700 u108 108),Z3086,Z3086⟩⟩,⟨⟨Z589,Z4896,Z589,Z589⟩,⟨Z1406,Z5994,Z1406,Z1406⟩,⟨(R u48 Z2248 48),Z6972,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨⟨Z35,Z3672,Z35,Z35⟩,⟨(R u79 Z753 79),(R Z5137 u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6270,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),Z7234,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z262,Z4032,Z262,Z262⟩,⟨(R Z1074 u86 86),(R (R Z5283 u20 20) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u36 Z1843 36),Z6568,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u49 Z2921 49),(R Z7575 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z455,Z4610,Z455,Z455⟩,⟨Z1316,Z5563,Z1316,Z1316⟩,⟨(R u36 Z2043 36),(R Z6786 u104 104),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z3124,Z7729,Z3124,Z3124⟩⟩,⟨⟨Z618,(R (R Z4929 u20 20) u84 84),Z618,Z618⟩,⟨Z1439,Z6040,Z1439,Z1439⟩,⟨Z2329,(R Z7006 u116 116),Z2329,Z2329⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u79 Z786 79),(R (R (R Z5193 u20 20) u84 84) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6322 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2645 u116 116),(R Z7260 u108 108),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z296 u86 86),Z4178,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1181,(R Z5316 u86 86),Z1181,Z1181⟩,⟨Z1913,Z6628,Z1913,Z1913⟩,⟨Z2978,(R Z7631 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R u106 Z498 106),(R (R (R Z4768 u20 20) u84 84) u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1332,(R Z5724 u126 126),Z1332,Z1332⟩,⟨Z2135,(R Z6843 u108 108),Z2135,Z2135⟩,⟨(R u63 Z3233 63),(R Z7762 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z688,(R Z4978 u126 126),Z688,Z688⟩,⟨Z1483,Z6112,Z1483,Z1483⟩,⟨Z2357,(R Z7102 u108 108),Z2357,Z2357⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z888 u20 20),(R (R Z5219 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z1773 36),Z6454,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u118 Z2791 118),(R Z7291 u116 116),(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4246 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1262,(R Z5360 u86 86),Z1262,Z1262⟩,⟨(R Z1945 u54 54),(R (R Z6680 u108 108) u116 116),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u63 Z3025 63),(R (R Z7668 u104 104) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4797 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1375,Z5830,Z1375,Z1375⟩,⟨(R (R u106 Z2188 106) u108 108),Z6907,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3259 127),(R (R Z7826 u104 104) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z709,Z5049,Z709,Z709⟩,⟨Z1506,(R Z6160 u116 116),Z1506,Z1506⟩,⟨(R u48 (R Z2476 u47 47) 48),Z7127,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z5086 u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R Z1548 u86 86) u126 126),Z6234,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u113 Z2534 113),Z7217,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3878,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z969,(R (R Z5255 u20 20) u84 84),Z969,Z969⟩,⟨(R u36 Z1829 36),Z6540,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2855,(R Z7448 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),(R Z4510 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1298,(R (R Z5411 u86 86) u126 126),Z1298,Z1298⟩,⟨(R Z2028 u104 104),Z6744,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3094,(R Z7707 u108 108),Z3094,Z3094⟩⟩,⟨⟨Z594,Z4908,Z594,Z594⟩,⟨(R Z1415 u20 20),Z6006,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2252,(R Z6979 u116 116),Z2252,Z2252⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z758,(R Z5147 u126 126),Z758,Z758⟩,⟨(R Z1628 u24 24),Z6278,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2575 113),Z7239,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z269,Z4080,Z269,Z269⟩,⟨Z1084,(R (R Z5300 u20 20) u84 84),Z1084,Z1084⟩,⟨Z1879,Z6580,Z1879,Z1879⟩,⟨(R u113 Z2940 113),Z7584,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4734 u20 20) u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1320,(R Z5597 u126 126),Z1320,Z1320⟩,⟨(R u48 (R u36 Z2048 36) 48),Z6819,(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨(R u127 Z3162 127),(R Z7738 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4935 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1445 u84 84),Z6068,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2340,(R (R Z7019 u104 104) u116 116),Z2340,Z2340⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u79 Z792 79),(R (R (R Z5197 u20 20) u84 84) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6404,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,Z7271,Z2700,Z2700⟩⟩,⟨⟨Z300,(R (R Z4197 u20 20) u84 84),Z300,Z300⟩,⟨(R u88 Z1228 88),(R Z5331 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1922,(R (R Z6642 u104 104) u116 116),Z1922,Z1922⟩,⟨(R Z2989 u42 42),(R Z7640 u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z502,(R (R Z4775 u20 20) u84 84),Z502,Z502⟩,⟨Z1336,Z5745,Z1336,Z1336⟩,⟨(R u106 Z2170 106),(R Z6853 u116 116),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7778 u104 104),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z693,(R Z5011 u126 126),Z693,Z693⟩,⟨Z1493,Z6130,Z1493,Z1493⟩,⟨(R u48 Z2364 48),Z7109,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3488⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3842,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5224 u20 20) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1811,(R Z6474 u108 108),Z1811,Z1811⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R Z7378 u104 104) u108 108),(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨Z360,(R Z4260 u86 86),Z360,Z360⟩,⟨Z1274,(R Z5365 u86 86),Z1274,Z1274⟩,⟨Z1957,(R Z6692 u116 116),Z1957,Z1957⟩,⟨(R u127 Z3049 127),(R Z7673 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4838,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1388,Z5860,Z1388,Z1388⟩,⟨Z2204,(R Z6914 u116 116),Z2204,Z2204⟩,⟨(R u63 Z3266 63),(R Z7833 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z715,(R (R Z5059 u20 20) u84 84),Z715,Z715⟩,⟨Z1510,Z6182,Z1510,Z1510⟩,⟨(R u49 Z2509 49),(R (R Z7153 u104 104) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z745 79),Z5104,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1552 u86 86) u126 126),Z6248,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u113 Z2538 113),Z7223,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1046,(R (R Z5260 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u36 Z1833 36),Z6548,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z7470 u104 104),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z437 65),Z4532,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1302,Z5462,Z1302,Z1302⟩,⟨(R u48 (R u36 Z2035 36) 48),Z6754,(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨Z3101,(R Z7714 u104 104),Z3101,Z3101⟩⟩,⟨⟨Z605,(R Z4920 u126 126),Z605,Z605⟩,⟨Z1423,Z6016,Z1423,Z1423⟩,⟨(R u36 Z2262 36),(R Z6987 u108 108),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3703,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z5167,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u88 Z1643 88),Z6292,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2595 49),(R Z7245 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z277,Z4116,Z277,Z277⟩,⟨(R Z1153 u24 24),(R (R Z5305 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1893,(R Z6592 u116 116),Z1893,Z1893⟩,⟨(R u113 Z2952 113),(R Z7592 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z486,Z4749,Z486,Z486⟩,⟨Z1324,Z5654,Z1324,Z1324⟩,⟨Z2095,Z6829,Z2095,Z2095⟩,⟨(R u127 Z3166 127),(R Z7748 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4941 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1469,(R Z6084 u108 108),Z1469,Z1469⟩,⟨Z2344,Z7041,Z2344,Z2344⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5203 u20 20) u84 84) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1725 36),(R Z6430 u108 108),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z7275 u104 104) u116 116),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4206 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5339 u86 86) u126 126),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z1926,(R Z6656 u108 108),Z1926,Z1926⟩,⟨Z2995,(R Z7647 u108 108),Z2995,Z2995⟩⟩,⟨⟨Z512,(R (R Z4782 u20 20) u84 84),Z512,Z512⟩,⟨Z1341,Z5790,Z1341,Z1341⟩,⟨(R u106 Z2180 106),(R (R Z6866 u104 104) u116 116),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3251 127),(R (R Z7788 u108 108) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z697,Z5031,Z697,Z697⟩,⟨Z1497,(R Z6142 u104 104),Z1497,Z1497⟩,⟨Z2383,(R Z7115 u116 116),Z2383,Z2383⟩,Z3495⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3854,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z934,(R (R Z5230 u20 20) u84 84),Z934,Z934⟩,⟨(R Z1815 u100 100),Z6492,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2814 63),Z7423,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4272 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1286,(R (R Z5372 u86 86) u126 126),Z1286,Z1286⟩,⟨(R u118 Z1967 118),Z6714,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u127 Z3057 127),(R Z7682 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z569,Z4868,Z569,Z569⟩,⟨Z1393,(R Z5872 u126 126),Z1393,Z1393⟩,⟨Z2230,Z6934,Z2230,Z2230⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7847 u108 108) u116 116),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z719,(R (R Z5064 u20 20) u84 84),Z719,Z719⟩,⟨Z1514,Z6200,Z1514,Z1514⟩,⟨(R u49 Z2515 49),(R (R Z7164 u108 108) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3661,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z749 79),Z5127,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6256,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),Z7228,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z244,(R Z3986 u86 86),Z244,Z244⟩,⟨Z1069,(R (R (R Z5267 u20 20) u84 84) u126 126),Z1069,Z1069⟩,⟨(R u36 Z1837 36),Z6556,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7567,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u65 Z447 65),Z4544,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1306,(R Z5531 u126 126),Z1306,Z1306⟩,⟨(R u48 Z2039 48),(R Z6761 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3120 u108 108),(R Z7723 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4924 u20 20) u84 84),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1430,Z6030,Z1430,Z1430⟩,⟨(R Z2319 u47 47),(R Z6994 u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3721,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z766 15),Z5185,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u88 Z1650 88),Z6310,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2633 113),(R Z7252 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z288,Z4148,Z288,Z288⟩,⟨(R u88 Z1159 88),(R (R (R Z5312 u20 20) u84 84) u126 126),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1900,(R Z6612 u108 108),Z1900,Z1900⟩,⟨(R u113 Z2958 113),(R Z7623 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4756,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1328,(R Z5679 u126 126),Z1328,Z1328⟩,⟨(R u106 Z2112 106),Z6835,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3199 u54 54),(R Z7753 u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4951 u86 86) u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1479,Z6102,Z1479,Z1479⟩,⟨(R u48 Z2350 48),Z7052,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5208 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z1758 106),(R Z6440 u116 116),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2743 113),(R (R Z7284 u108 108) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4232 u20 20) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1247,(R (R Z5351 u86 86) u126 126),Z1247,Z1247⟩,⟨Z1933,Z6672,Z1933,Z1933⟩,⟨(R u106 Z3007 106),(R Z7657 u116 116),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4790 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1366,(R Z5810 u126 126),Z1366,Z1366⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6894 u104 104),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3255 127),(R (R Z7809 u108 108) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z705,Z5042,Z705,Z705⟩,⟨Z1502,(R Z6152 u108 108),Z1502,Z1502⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7121 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3517⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3862,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z940 u20 20),(R (R Z5235 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1821 36),Z6512,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z2837 127),(R Z7431 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4328,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1290,(R Z5388 u86 86),Z1290,Z1290⟩,⟨Z1977,Z6722,Z1977,Z1977⟩,⟨Z3068,(R Z7692 u108 108),Z3068,Z3068⟩⟩,⟨⟨Z581,Z4878,Z581,Z581⟩,⟨Z1398,Z5966,Z1398,Z1398⟩,⟨(R Z2238 u108 108),Z6942,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z723,(R (R (R Z5072 u20 20) u84 84) u126 126),Z723,Z723⟩,⟨Z1518,Z6210,Z1518,Z1518⟩,⟨(R u113 Z2526 113),(R Z7171 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z732 15),(R Z5079 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1532,Z6220,Z1532,Z1532⟩,⟨(R u113 Z2531 113),(R Z7199 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3873,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z965 u84 84),(R (R (R Z5246 u20 20) u84 84) u126 126),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u36 Z1826 36),Z6534,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u127 Z2849 127),(R Z7441 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4472,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1295,(R Z5406 u86 86),Z1295,Z1295⟩,⟨(R Z2024 u104 104),Z6737,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3087,Z7701,Z3087,Z3087⟩⟩,⟨⟨Z590,(R Z4897 u126 126),Z590,Z590⟩,⟨Z1407,Z5996,Z1407,Z1407⟩,⟨(R u48 Z2249 48),(R Z6975 u104 104),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z754 79),Z5139,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6272,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z7235 u116 116),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨Z263,(R (R Z4054 u20 20) u84 84),Z263,Z263⟩,⟨Z1075,(R (R (R Z5284 u20 20) u84 84) u126 126),Z1075,Z1075⟩,⟨(R u36 Z1844 36),Z6572,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u49 Z2926 49),Z7577,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z459,Z4632,Z459,Z459⟩,⟨Z1317,(R Z5576 u126 126),Z1317,Z1317⟩,⟨(R u48 Z2044 48),(R Z6788 u108 108),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u63 Z3127 63),(R Z7731 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4931 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1441 u84 84),Z6054,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨Z2331,(R Z7013 u116 116),Z2331,Z2331⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z787 79),(R (R (R Z5194 u20 20) u84 84) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6330 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2661 36),(R Z7262 u116 116),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R Z297 u86 86),(R (R (R Z4190 u20 20) u84 84) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u88 Z1216 88),(R Z5327 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1918,(R Z6630 u104 104),Z1918,Z1918⟩,⟨(R Z2986 u42 42),(R Z7636 u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z499,(R (R Z4770 u20 20) u84 84),Z499,Z499⟩,⟨Z1333,Z5729,Z1333,Z1333⟩,⟨(R u106 Z2167 106),(R Z6845 u116 116),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3234 63),(R Z7767 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z689,Z4991,Z689,Z689⟩,⟨Z1490,Z6120,Z1490,Z1490⟩,⟨Z2358,(R Z7104 u116 116),Z2358,Z2358⟩,Z3462⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,⟨Z889,(R (R Z5220 u20 20) u84 84),Z889,Z889⟩,⟨(R u36 Z1774 36),Z6456,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R (R u118 Z2800 118) u126 126),(R Z7346 u104 104),(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4250 u20 20) u84 84) u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1265,(R Z5361 u86 86),Z1265,Z1265⟩,⟨(R Z1948 u54 54),(R Z6686 u108 108),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u63 Z3036 63),(R Z7669 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4817,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1376,Z5835,Z1376,Z1376⟩,⟨Z2189,(R Z6910 u104 104),Z2189,Z2189⟩,⟨(R u127 Z3261 127),(R (R Z7827 u104 104) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z710,(R Z5050 u126 126),Z710,Z710⟩,⟨Z1507,Z6170,Z1507,Z1507⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z7130 u104 104),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z742 79),(R (R Z5087 u86 86) u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1549 u126 126),Z6242,(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u113 Z2535 113),Z7219,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3879,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1023,(R (R Z5256 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u36 Z1830 36),(R Z6542 u104 104),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2859,(R Z7450 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z4520,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1299,(R (R Z5417 u86 86) u126 126),Z1299,Z1299⟩,⟨Z2029,Z6747,Z2029,Z2029⟩,⟨Z3095,Z7708,Z3095,Z3095⟩⟩,⟨⟨Z599,Z4910,Z599,Z599⟩,⟨(R Z1416 u20 20),Z6008,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u48 (R u36 Z2259 36) 48),Z6981,(R u48 (R u36 Z2259 36) 48),(R u48 (R u36 Z2259 36) 48)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z759 15),Z5160,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1629,Z6280,Z1629,Z1629⟩,⟨(R u113 Z2576 113),(R Z7241 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z270,Z4098,Z270,Z270⟩,⟨Z1093,(R (R Z5301 u20 20) u84 84),Z1093,Z1093⟩,⟨Z1880,(R Z6584 u108 108),Z1880,Z1880⟩,⟨(R u113 Z2943 113),(R Z7585 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4742,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1321,(R Z5607 u126 126),Z1321,Z1321⟩,⟨(R u36 Z2049 36),(R Z6822 u104 104),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3163 127),(R Z7741 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4936 u20 20) u84 84) u126 126),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1446 u84 84),(R Z6074 u104 104),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨Z2341,(R Z7027 u108 108),Z2341,Z2341⟩,Z3418⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5199 u20 20) u84 84) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6410,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R Z7272 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4198 u20 20) u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5332 u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1923,(R (R Z6644 u104 104) u116 116),Z1923,Z1923⟩,⟨(R Z2990 u42 42),Z7642,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4776 u20 20) u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1338,Z5750,Z1338,Z1338⟩,⟨(R u106 Z2171 106),(R Z6858 u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3248 127),(R (R Z7779 u104 104) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z694,Z5027,Z694,Z694⟩,⟨Z1494,Z6132,Z1494,Z1494⟩,⟨Z2368,(R Z7111 u104 104),Z2368,Z2368⟩,Z3489⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3847,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z914 u84 84),(R (R Z5226 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1812 u100 100),(R Z6476 u108 108),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z7411,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨Z366,(R Z4267 u86 86),Z366,Z366⟩,⟨Z1282,(R Z5367 u86 86),Z1282,Z1282⟩,⟨(R u118 Z1958 118),(R Z6706 u116 116),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u127 Z3050 127),(R Z7678 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4848 u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1389,(R Z5862 u126 126),Z1389,Z1389⟩,⟨(R Z2212 u47 47),Z6916,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7834 u108 108) u116 116),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z716,(R (R Z5060 u20 20) u84 84),Z716,Z716⟩,⟨Z1511,Z6190,Z1511,Z1511⟩,⟨(R u49 Z2510 49),(R Z7154 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z746 79),Z5110,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1553,Z6250,Z1553,Z1553⟩,⟨(R u113 Z2540 113),(R Z7224 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3978,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1048,(R (R Z5262 u20 20) u84 84),Z1048,Z1048⟩,⟨(R u36 Z1834 36),(R Z6550 u108 108),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2884 u24 24),(R (R Z7471 u104 104) u116 116),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z440 65),Z4534,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1303,Z5509,Z1303,Z1303⟩,⟨(R u36 Z2036 36),Z6755,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3110,(R (R Z7715 u104 104) u116 116),Z3110,Z3110⟩⟩,⟨⟨Z608,(R (R (R Z4921 u20 20) u84 84) u86 86),Z608,Z608⟩,⟨Z1424,(R Z6018 u116 116),Z1424,Z1424⟩,⟨Z2295,Z6988,Z2295,Z2295⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3706,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z763 15),Z5169,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u88 Z1646 88),Z6302,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2597 49),Z7247,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z282,(R (R Z4122 u20 20) u84 84),Z282,Z282⟩,⟨(R Z1154 u24 24),(R (R (R Z5306 u20 20) u84 84) u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1894,Z6600,Z1894,Z1894⟩,⟨(R u113 Z2953 113),(R (R Z7613 u104 104) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z488,(R Z4750 u126 126),Z488,Z488⟩,⟨Z1325,Z5660,Z1325,Z1325⟩,⟨(R Z2107 u42 42),Z6830,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3175 u126 126),(R (R Z7749 u104 104) u108 108),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4943 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1470,(R Z6090 u116 116),Z1470,Z1470⟩,⟨Z2345,Z7042,Z2345,Z2345⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1737 u42 42),(R Z6432 u108 108),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7277 u104 104),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4210 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5340 u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z1928,Z6660,Z1928,Z1928⟩,⟨(R u106 Z3001 106),(R Z7649 u116 116),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4783 u20 20) u84 84) u126 126),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1343,Z5793,Z1343,Z1343⟩,⟨(R u106 Z2181 106),(R (R Z6875 u108 108) u116 116),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3252 127),(R (R Z7798 u104 104) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z702,Z5033,Z702,Z702⟩,⟨Z1499,(R Z6144 u104 104),Z1499,Z1499⟩,⟨(R u106 Z2392 106),Z7117,(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3496⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3858,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z935,(R (R Z5232 u20 20) u84 84),Z935,Z935⟩,⟨Z1817,Z6494,Z1817,Z1817⟩,⟨(R u63 Z2815 63),Z7424,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4302 u86 86),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1287,(R Z5382 u86 86),Z1287,Z1287⟩,⟨(R u118 Z1969 118),Z6716,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u127 Z3061 127),Z7684,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z577,Z4870,Z577,Z577⟩,⟨Z1394,Z5958,Z1394,Z1394⟩,⟨Z2235,Z6936,Z2235,Z2235⟩,⟨(R u63 Z3271 63),(R Z7850 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z720,(R (R Z5068 u20 20) u84 84),Z720,Z720⟩,⟨Z1515,Z6202,Z1515,Z1515⟩,⟨(R u49 Z2518 49),(R Z7166 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z750 79),Z5129,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6260,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),Z7229,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z247,Z4002,Z247,Z247⟩,⟨(R Z1070 u86 86),(R (R Z5279 u20 20) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u36 Z1838 36),(R Z6558 u116 116),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2912,(R Z7571 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z449 65),Z4548,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1307,Z5537,Z1307,Z1307⟩,⟨Z2040,Z6763,Z2040,Z2040⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7724 u108 108) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4925 u20 20) u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1432,Z6032,Z1432,Z1432⟩,⟨Z2326,(R Z6996 u108 108),Z2326,Z2326⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z5186 u126 126),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1655,Z6312,Z1655,Z1655⟩,⟨(R u113 Z2634 113),(R Z7254 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z291,Z4158,Z291,Z291⟩,⟨(R u88 Z1161 88),(R Z5313 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1901,Z6616,Z1901,Z1901⟩,⟨Z2961,(R (R Z7624 u108 108) u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u106 Z495 106),Z4757,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1329,Z5700,Z1329,Z1329⟩,⟨(R u106 Z2113 106),(R Z6836 u116 116),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3200,(R Z7754 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),Z4961,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1480,Z6104,Z1480,Z1480⟩,⟨(R u48 Z2351 48),Z7095,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z885 u20 20),(R (R Z5209 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1761 u100 100),Z6448,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2744 113),(R Z7286 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4234 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1256,(R Z5352 u86 86),Z1256,Z1256⟩,⟨Z1937,(R Z6674 u108 108),Z1937,Z1937⟩,⟨(R u106 Z3011 106),(R Z7660 u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4791 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1369,Z5825,Z1369,Z1369⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6896 u108 108),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3256 127),(R (R Z7818 u104 104) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z706,Z5044,Z706,Z706⟩,⟨Z1503,Z6154,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7123 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3525⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z3863,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z941 u20 20),(R (R Z5236 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u36 Z1822 36),(R Z6514 u108 108),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2840 127),Z7434,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4374,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1291,(R (R Z5389 u86 86) u126 126),Z1291,Z1291⟩,⟨Z1978,(R Z6724 u104 104),Z1978,Z1978⟩,⟨Z3071,Z7693,Z3071,Z3071⟩⟩,⟨⟨Z582,Z4880,Z582,Z582⟩,⟨Z1400,Z5968,Z1400,Z1400⟩,⟨(R Z2240 u108 108),(R Z6943 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z726 15),(R Z5074 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1519,Z6212,Z1519,Z1519⟩,⟨(R u113 Z2527 113),Z7192,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z735 15),(R Z5083 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1538,(R Z6222 u116 116),Z1538,Z1538⟩,⟨(R u113 Z2532 113),Z7215,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3874,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z966 u84 84),(R (R Z5247 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u36 Z1827 36),Z6536,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u127 Z2850 127),Z7444,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4482,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1296,(R Z5409 u86 86),Z1296,Z1296⟩,⟨(R Z2025 u104 104),(R Z6741 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3091,(R Z7702 u116 116),Z3091,Z3091⟩⟩,⟨⟨Z591,(R Z4903 u126 126),Z591,Z591⟩,⟨Z1410,(R Z6002 u104 104),Z1410,Z1410⟩,⟨(R u36 Z2250 36),(R Z6977 u108 108),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3682,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z755 79),Z5145,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1606,(R Z6274 u108 108),Z1606,Z1606⟩,⟨(R u118 (R u113 Z2573 113) 118),Z7237,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨Z267,(R Z4058 u86 86),Z267,Z267⟩,⟨Z1081,(R (R Z5289 u20 20) u84 84),Z1081,Z1081⟩,⟨Z1871,(R Z6574 u104 104),Z1871,Z1871⟩,⟨(R u49 Z2929 49),(R Z7581 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z460,Z4686,Z460,Z460⟩,⟨Z1318,(R Z5580 u126 126),Z1318,Z1318⟩,⟨(R u48 Z2045 48),(R Z6790 u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u63 Z3128 63),(R Z7734 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4932 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1442 u84 84),Z6058,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2338,(R (R Z7017 u104 104) u108 108),Z2338,Z2338⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u79 Z789 79),(R (R (R Z5195 u20 20) u84 84) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6332 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2664 36),Z7264,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z298 u86 86),(R (R (R Z4191 u20 20) u84 84) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u88 Z1217 88),(R Z5328 u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z1919,(R (R Z6634 u104 104) u108 108),Z1919,Z1919⟩,⟨Z2987,(R Z7638 u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4771 u20 20) u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1334,(R Z5731 u126 126),Z1334,Z1334⟩,⟨(R u106 Z2168 106),(R Z6849 u104 104),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3238 63),(R Z7771 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z690,(R Z5001 u126 126),Z690,Z690⟩,⟨Z1491,Z6124,Z1491,Z1491⟩,⟨(R u48 Z2362 48),Z7106,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3465⟩⟩,⟨⟨⟨Z141,Z3831,Z141,Z141⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z5222 u20 20) u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1808,Z6460,Z1808,Z1808⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),(R Z7355 u104 104),(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4252 u20 20) u84 84) u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1268,(R (R Z5362 u86 86) u126 126),Z1268,Z1268⟩,⟨Z1955,(R Z6688 u108 108),Z1955,Z1955⟩,⟨(R u63 Z3037 63),(R (R Z7670 u104 104) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4818,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1377,(R Z5836 u126 126),Z1377,Z1377⟩,⟨Z2191,(R Z6912 u108 108),Z2191,Z2191⟩,⟨(R u127 Z3263 127),(R Z7829 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z711,(R Z5056 u126 126),Z711,Z711⟩,⟨Z1508,Z6172,Z1508,Z1508⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z7132 u108 108),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z743 79),Z5089,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1550 u86 86) u126 126),Z6244,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u113 Z2536 113),(R Z7220 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1025,(R (R (R Z5257 u20 20) u84 84) u126 126),Z1025,Z1025⟩,⟨(R u36 Z1831 36),(R Z6544 u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2880 u54 54),(R Z7458 u116 116),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u1 Z426 1),Z4522,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1300,Z5418,Z1300,Z1300⟩,⟨(R u48 Z2032 48),Z6749,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3096,(R Z7712 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z602,Z4916,Z602,Z602⟩,⟨(R Z1418 u20 20),(R Z6010 u108 108),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u48 (R u36 Z2260 36) 48),Z6982,(R u48 (R u36 Z2260 36) 48),(R u48 (R u36 Z2260 36) 48)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3697,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z760 15),(R Z5164 u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1630 u24 24),(R Z6282 u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2577 113),(R Z7243 u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z272,Z4100,Z272,Z272⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R (R Z5302 u20 20) u84 84) u126 126),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1885,Z6588,Z1885,Z1885⟩,⟨(R u113 Z2946 113),Z7587,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z484 u42 42),Z4745,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1322,Z5629,Z1322,Z1322⟩,⟨(R u48 Z2050 48),(R Z6824 u108 108),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z3164 127),(R Z7743 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4939 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1447,Z6078,Z1447,Z1447⟩,⟨Z2342,(R (R Z7028 u108 108) u116 116),Z2342,Z2342⟩,Z3420⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5200 u20 20) u84 84) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6412,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z7273 u104 104) u108 108),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4199 u20 20) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5335 u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1924,(R Z6650 u104 104),Z1924,Z1924⟩,⟨(R Z2991 u42 42),Z7643,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4778 u20 20) u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1339,(R Z5751 u126 126),Z1339,Z1339⟩,⟨(R u106 Z2172 106),(R (R Z6864 u104 104) u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3249 127),(R Z7782 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z695,(R Z5028 u126 126),Z695,Z695⟩,⟨Z1495,Z6136,Z1495,Z1495⟩,⟨(R u106 Z2379 106),(R Z7113 u108 108),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3491⟩⟩,⟨⟨⟨Z172,Z3848,Z172,Z172⟩,⟨(R Z915 u86 86),(R (R Z5227 u20 20) u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1813 u100 100),(R Z6482 u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z7412,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨Z375,(R Z4270 u86 86),Z375,Z375⟩,⟨Z1283,(R Z5370 u86 86),Z1283,Z1283⟩,⟨Z1959,(R Z6708 u116 116),Z1959,Z1959⟩,⟨(R u127 Z3051 127),(R (R Z7679 u108 108) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z562,Z4857,Z562,Z562⟩,⟨Z1390,(R Z5867 u126 126),Z1390,Z1390⟩,⟨(R Z2214 u47 47),Z6917,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3268 63),(R (R Z7843 u108 108) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z717,(R (R Z5061 u20 20) u84 84),Z717,Z717⟩,⟨Z1512,Z6194,Z1512,Z1512⟩,⟨(R u49 Z2511 49),(R Z7157 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3654,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z747 79),(R Z5114 u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6252,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z7226,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z238 65),Z3980,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1063,(R (R Z5265 u20 20) u84 84),Z1063,Z1063⟩,⟨(R u36 Z1835 36),(R Z6552 u108 108),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2885 u24 24) u54 54),(R Z7479 u108 108),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z441 65),Z4536,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1304,Z5510,Z1304,Z1304⟩,⟨(R u36 Z2037 36),(R Z6757 u104 104),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7717 u104 104),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z612,(R (R Z4922 u20 20) u84 84),Z612,Z612⟩,⟨Z1426,(R Z6020 u116 116),Z1426,Z1426⟩,⟨Z2300,(R Z6989 u116 116),Z2300,Z2300⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u15 Z764 15),Z5170,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u88 Z1647 88),Z6304,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2598 49),Z7248,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z284,Z4142,Z284,Z284⟩,⟨(R u88 Z1156 88),(R (R Z5310 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1896,(R Z6604 u104 104),Z1896,Z1896⟩,⟨(R u113 Z2955 113),(R Z7614 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4751 u20 20) u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1326,Z5661,Z1326,Z1326⟩,⟨(R Z2108 u42 42),(R Z6832 u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3196,(R Z7750 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z657 79),(R Z4946 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1471,(R Z6092 u116 116),Z1471,Z1471⟩,⟨Z2347,(R Z7046 u104 104),Z2347,Z2347⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z1755 106),Z6434,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2738 113),Z7282,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4222 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1235,(R Z5341 u86 86),Z1235,Z1235⟩,⟨Z1929,(R Z6664 u116 116),Z1929,Z1929⟩,⟨(R u106 Z3005 106),(R Z7653 u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4785 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1362,Z5805,Z1362,Z1362⟩,⟨(R u106 Z2182 106),(R Z6877 u108 108),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3253 127),(R Z7799 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z703,Z5034,Z703,Z703⟩,⟨Z1500,Z6148,Z1500,Z1500⟩,⟨(R (R Z2398 u112 112) u126 126),Z7118,(R (R Z2398 u112 112) u126 126),(R (R Z2398 u112 112) u126 126)⟩,Z3498⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3860,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z937,(R (R Z5233 u20 20) u84 84),Z937,Z937⟩,⟨(R u36 Z1819 36),Z6496,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u63 Z2826 63),(R Z7427 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4306 u86 86),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1288,(R Z5384 u86 86),Z1288,Z1288⟩,⟨(R u118 Z1970 118),Z6720,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u127 Z3062 127),Z7688,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z579,Z4873,Z579,Z579⟩,⟨Z1395,Z5960,Z1395,Z1395⟩,⟨(R Z2236 u108 108),(R Z6939 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z721,(R (R Z5070 u20 20) u84 84),Z721,Z721⟩,⟨Z1516,(R Z6206 u104 104),Z1516,Z1516⟩,⟨(R u49 Z2524 49),(R Z7167 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3666,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z751 79),Z5135,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6264,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),(R Z7231 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z251,Z4006,Z251,Z251⟩,⟨(R Z1071 u86 86),(R (R Z5280 u20 20) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u36 Z1839 36),(R Z6560 u116 116),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u49 Z2917 49),(R Z7573 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4550 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1308,(R Z5541 u126 126),Z1308,Z1308⟩,⟨(R u48 (R u36 Z2041 36) 48),Z6782,(R u48 (R u36 Z2041 36) 48),(R u48 (R u36 Z2041 36) 48)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7726 u108 108),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4926 u20 20) u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1433,Z6034,Z1433,Z1433⟩,⟨Z2327,(R Z6998 u116 116),Z2327,Z2327⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z5191 u126 126),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1659,Z6314,Z1659,Z1659⟩,⟨(R u113 Z2635 113),Z7256,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4160,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 Z1162 88),(R Z5314 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1905,(R Z6620 u116 116),Z1905,Z1905⟩,⟨Z2965,(R Z7626 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z496,Z4763,Z496,Z496⟩,⟨Z1330,(R Z5707 u126 126),Z1330,Z1330⟩,⟨(R u106 Z2115 106),Z6839,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3201 u54 54),(R Z7759 u108 108),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z669,Z4973,Z669,Z669⟩,⟨Z1481,Z6106,Z1481,Z1481⟩,⟨(R u48 Z2352 48),Z7096,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z886 u20 20),(R (R Z5210 u20 20) u84 84),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1765,Z6450,Z1765,Z1765⟩,⟨(R u113 Z2745 113),(R Z7287 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4236 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1259,(R Z5354 u86 86),Z1259,Z1259⟩,⟨Z1939,(R Z6676 u108 108),Z1939,Z1939⟩,⟨(R Z3013 u126 126),(R Z7662 u108 108),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4794 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1370,Z5826,Z1370,Z1370⟩,⟨(R (R u106 Z2186 106) u108 108),Z6904,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3257 127),(R (R Z7823 u104 104) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z707,Z5045,Z707,Z707⟩,⟨Z1504,Z6156,Z1504,Z1504⟩,⟨(R u48 Z2465 48),Z7124,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3528⟩⟩,⟨⟨⟨Z194,Z3864,Z194,Z194⟩,⟨Z960,(R (R Z5241 u20 20) u84 84),Z960,Z960⟩,⟨(R u36 Z1823 36),(R Z6516 u108 108),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u127 Z2841 127),(R Z7437 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z390,Z4380,Z390,Z390⟩,⟨Z1292,(R Z5391 u86 86),Z1292,Z1292⟩,⟨(R Z2001 u47 47),(R Z6726 u108 108),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z3082,(R Z7694 u116 116),Z3082,Z3082⟩⟩,⟨⟨Z587,Z4881,Z587,Z587⟩,⟨Z1401,Z5990,Z1401,Z1401⟩,⟨Z2241,Z6959,Z2241,Z2241⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z727 15),(R Z5075 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1520,(R Z6214 u108 108),Z1520,Z1520⟩,⟨(R u113 Z2528 113),(R Z7195 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30147 ok30147)
