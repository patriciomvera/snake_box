import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s25971 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195253) (lf 57349) (lf 57349)) (node (lf 12953329809) (lf 1135019268766662714) (lf 12953329809) (lf 12953329809)) (node (lf 50033618214931) (lf 891820484734795844) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147479) (lf 882806689282687032) (lf 8121147479) (lf 8121147479))) (node (node (lf 83572548509828) (lf 136349106503696) (lf 83572548509828) (lf 83572548509828)) (node (lf 1089971177462849682) (lf 1135030265090900064) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9224371956933029609626) (lf 1098953083653816328) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 140754468946164)) (node (node (lf 10182728842672787832836) (lf 1134992876326158364) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136901614297241) (lf 127556167467020) (lf 136901614297241) (lf 136901614297241)) (node (lf 7852597349) (lf 1098976173398310924) (lf 7852597349) (lf 7852597349)) (lf 3260685)) (node (node (lf 12550627475) (lf 16912449576) (lf 12550627475) (lf 12550627475)) (node (lf 13758931077) (lf 122609640030250) (lf 13758931077) (lf 13758931077)) (node (lf 7584211023) (lf 91263491981350) (lf 7584211023) (lf 7584211023)) (lf 3227973))) (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 56628540137479) (lf 981896881838440512) (lf 56628540137479) (lf 56628540137479)) (node (lf 1810629) (lf 1099000917779185732) (lf 1810629) (lf 1810629)) (node (lf 70926621122665) (lf 107759387836476) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1206980094170578948) (lf 10200875032) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101716973740181) (lf 122604673400840) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832853149) (lf 74774038790152) (lf 14832853149) (lf 14832853149)) (lf 2056439)) (node (node (lf 10537312389) (lf 9150422815860589019164) (lf 10537312389) (lf 10537312389)) (node (lf 137451705688242) (lf 105013293056020) (lf 137451705688242) (lf 137451705688242)) (node (lf 7449927719) (lf 1044956066809085964) (lf 7449927719) (lf 7449927719)) (lf 3391773)) (node (node (lf 51131384569869) (lf 7084387492795500675124) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663051) (lf 1004411580500721714) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 882806686598234154) (lf 1974385) (lf 1974385)) (lf 3211601))) (node (node (node (lf 2617319431) (lf 684626310882066448) (lf 2617319431) (lf 2617319431)) (node (lf 10920940896786378440712) (lf 119860592590926) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12618104422856248573974) (lf 990907373118521426) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445854497302812360888) (lf 1098986069003436100) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13892706439) (lf 102264782405656) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418983) (lf 1004411577682149384) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 891787497708158984) (lf 778331) (lf 778331)) (lf 8658034785)) (node (node (lf 12282159251) (lf 1135019266753396764) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 1098959680724262932) (lf 532543) (lf 532543)) (node (lf 66528037642281) (lf 6789203541226405904404) (lf 66528037642281) (lf 66528037642281)) (lf 3309867)) (node (node (lf 1319063) (lf 1008918478797406260) (lf 1319063) (lf 1319063)) (node (lf 8634058123378647646346) (lf 1004410481391730744) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255332435) (lf 7748461271151486107698) (lf 8255332435) (lf 8255332435)) (lf 3391835))) (node (node (node (lf 1122313) (lf 95667175669776) (lf 1122313) (lf 1122313)) (node (lf 1974465) (lf 136355548954736) (lf 1974465) (lf 1974465)) (node (lf 67626206978131) (lf 127550597431391) (lf 67626206978131) (lf 67626206978131)) (lf 9298289549712696230074)) (node (node (lf 5570207763) (lf 963882480644571160) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 12818137100) (lf 66524279136281) (lf 66524279136281)) (node (lf 876647) (lf 81367887151116) (lf 876647) (lf 876647)) (lf 3187075)) (node (node (lf 12416393367) (lf 864793387331960872) (lf 12416393367) (lf 12416393367)) (node (lf 1153027620231119008) (lf 1044940128051331110) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315742763) (lf 990873288056471572) (lf 7315742763) (lf 7315742763)) (lf 3391803)) (node (node (lf 2214830097) (lf 138550679928886) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998051014) (lf 115461539381308) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936103172250681396) (lf 9002902918560800620594) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3342691)))) (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 319523) (lf 9298239979323086733370) (lf 319523) (lf 319523)) (node (lf 12470512453668770955282) (lf 945863686705791044) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986667575) (lf 8560235107285029503032) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033271307) (lf 1117004867438575632) (lf 5033271307) (lf 5033271307)) (node (lf 33538930286643) (lf 8265123242996786741326) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332555816989) (lf 666607515668217864) (lf 53332555816989) (lf 53332555816989)) (lf 140754468896988)) (node (node (lf 10182836931263069331460) (lf 7084360458003596869660) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1116998273120780468) (lf 14966161420) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7852564549) (lf 1044936275599491084) (lf 7852564549) (lf 7852564549)) (lf 3178773)) (node (node (lf 14698373275) (lf 6863008546213539004462) (lf 14698373275) (lf 14698373275)) (node (lf 12027736550504854511682) (lf 12818677802) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449927759) (lf 7231952430489609371686) (lf 7449927759) (lf 7449927759)) (lf 3162439))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 1135019269169315904) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613973) (lf 1004423676470984774) (lf 1613973) (lf 1613973)) (node (lf 13872496543863466164280) (lf 108858899480636) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5301739535) (lf 1134990677302902808) (lf 5301739535) (lf 5301739535)) (node (lf 134702322573461) (lf 1004393985495842824) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980386013) (lf 7748434226463977652232) (lf 16980386013) (lf 16980386013)) (lf 2023663)) (node (node (lf 1237015) (lf 8265006121918684200988) (lf 1237015) (lf 1237015)) (node (lf 35738222026781) (lf 1004410478975811604) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577798375) (lf 1099005860212703244) (lf 16577798375) (lf 16577798375)) (lf 3359007)) (node (node (lf 121506840682645) (lf 918839889179967540) (lf 121506840682645) (lf 121506840682645)) (node (lf 12175328513094792527882) (lf 1044932977064665138) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926084186217) (lf 107756703416362) (lf 70926084186217) (lf 70926084186217)) (lf 3342673))) (node (node (node (lf 2617434119) (lf 9150269686876188377104) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 138552290541646) (lf 1433647) (lf 1433647)) (node (lf 1843415) (lf 115455969452114) (lf 1843415) (lf 1843415)) (node (lf 8389615675) (lf 9003056064037875679324) (lf 8389615675) (lf 8389615675))) (node (node (lf 1140973577) (lf 8265006119719660945432) (lf 1140973577) (lf 1140973577)) (node (lf 9076653869361651826838) (lf 1004423672310235144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827035) (lf 74774038937608) (lf 1827035) (lf 1827035)) (lf 8657838145)) (node (node (lf 1253401) (lf 9298275991627431346204) (lf 1253401) (lf 1253401)) (node (lf 1581247) (lf 860285396503117862) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860028456) (lf 801722104780570644) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3162419)) (node (node (lf 1269911) (lf 7084387493895012302902) (lf 1269911) (lf 1269911)) (node (lf 120960038027460) (lf 1004423675531460664) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846332147) (lf 891810587452342322) (lf 16846332147) (lf 16846332147)) (lf 3244381))) (node (node (node (lf 79790579942186610048679940) (lf 918834389205827600) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 32439284441139) (lf 1008919579919646798) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357961242) (lf 1099005867393450088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68727732084797)) (node (node (lf 5570453523) (lf 1117004867975446552) (lf 5570453523) (lf 5570453523)) (node (lf 31339638497305) (lf 105015708942348) (lf 31339638497305) (lf 31339638497305)) (node (lf 942187) (lf 990883183660941324) (lf 942187) (lf 942187)) (lf 3260675)) (node (node (lf 10805780617) (lf 1135009369000722472) (lf 10805780617) (lf 10805780617)) (node (lf 680003) (lf 1099000915765919782) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 882786898073387028) (lf 16040943819) (lf 16040943819)) (lf 3522875)) (node (node (lf 4362346521) (lf 9298122883533751631926) (lf 4362346521) (lf 4362346521)) (node (lf 8781650092016033906830) (lf 120952655151164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320629) (lf 990889781804892210) (lf 136905641320629) (lf 136905641320629)) (lf 3178861)))) (node (node (node (node (lf 286739) (lf 3506553) (lf 286739) (lf 286739)) (node (lf 1876149) (lf 117660629778496) (lf 1876149) (lf 1876149)) (node (lf 8929206034056095482002) (lf 1004423676336767044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 9003002001051137835064) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624369291) (lf 7084252369413516525592) (lf 13624369291) (lf 13624369291)) (node (lf 64325524299827) (lf 122606687084582) (lf 64325524299827) (lf 64325524299827)) (node (lf 1567305453124927516) (lf 9002677715489687502856) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 974959)) (node (node (lf 10537312403) (lf 6863008536317934354460) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 860278798225293332) (lf 1531963) (lf 1531963)) (node (lf 2007269) (lf 120952453562380) (lf 2007269) (lf 2007269)) (lf 3293461)) (node (node (lf 51129237069845) (lf 13691633710) (lf 51129237069845) (lf 51129237069845)) (node (lf 127008023109831) (lf 134155384815658) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194347) (lf 990883183661121574) (lf 16175194347) (lf 16175194347)) (lf 3162443))) (node (node (node (lf 10000343173) (lf 10469269532) (lf 10000343173) (lf 10000343173)) (node (lf 126455515504774) (lf 13826097230) (lf 126455515504774) (lf 126455515504774)) (node (lf 16443285653) (lf 1098987168514957382) (lf 16443285653) (lf 16443285653)) (node (lf 136905775456441) (lf 120953527566396) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5301985295) (lf 918833290231054360) (lf 5301985295) (lf 5301985295)) (node (lf 1098979476296319124) (lf 1004400582565707784) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103322218653) (lf 828737102253850632) (lf 139103322218653) (lf 139103322218653)) (lf 1958079)) (node (node (lf 5838675991) (lf 113260167282716) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 1004418175557320724) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 747678909252026388) (lf 16040911015) (lf 16040911015)) (lf 3522847)) (node (node (lf 120957017759898) (lf 117659824472116) (lf 120957017759898) (lf 120957017759898)) (node (lf 113813212455051) (lf 105015306715186) (lf 113813212455051) (lf 113813212455051)) (node (lf 17248952553) (lf 107759387836458) (lf 17248952553) (lf 17248952553)) (lf 3277139))) (node (node (node (lf 10134560903) (lf 7895909104260166680592) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852366) (lf 138552827412566) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101255833) (lf 1044956072647655516) (lf 15101255833) (lf 15101255833)) (lf 16980599019)) (node (node (lf 10035172900632860393480) (lf 113259898847256) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772813353) (lf 122604674187272) (lf 31339772813353) (lf 31339772813353)) (node (lf 8657838173) (lf 9002956938666584981512) (lf 8657838173) (lf 8657838173)) (lf 17249050817)) (node (node (lf 31338296188937) (lf 12080021544) (lf 31338296188937) (lf 31338296188937)) (node (lf 1581121) (lf 105014501015590) (lf 1581121) (lf 1581121)) (node (lf 1117024664621465828) (lf 7305739396888977145876) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3326259)) (node (node (lf 1237135) (lf 9150449851752004452406) (lf 1237135) (lf 1237135)) (node (lf 14765629636) (lf 1098983324787834936) (lf 14765629636) (lf 14765629636)) (node (lf 16846315699) (lf 97863783120946) (lf 16846315699) (lf 16846315699)) (lf 3375457))) (node (node (node (lf 9740061028098951421958) (lf 105562780467216) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 92487031301390908245950482) (lf 1008923977966157910) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139083) (lf 747672307484426248) (lf 138003542139083) (lf 138003542139083)) (lf 70926889558077)) (node (node (lf 14161436819) (lf 9150593950447406153752) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023593) (lf 14965768204) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925349) (lf 107756703268876) (lf 1925349) (lf 1925349)) (lf 3326211)) (node (node (lf 3959660571) (lf 1135012667535654952) (lf 3959660571) (lf 3959660571)) (node (lf 1728707) (lf 122607894986794) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 909808495837659156) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375425)) (node (node (lf 6510092321) (lf 8855301948771138011194) (lf 6510092321) (lf 6510092321)) (node (lf 7584096273) (lf 127558314950716) (lf 7584096273) (lf 7584096273)) (node (lf 16980582645) (lf 1098976173398786098) (lf 16980582645) (lf 16980582645)) (lf 3309933)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 136352327729216) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728661) (lf 107759388057668) (lf 1728661) (lf 1728661)) (node (lf 16577650871) (lf 891820483057057852) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887580933094851559428) (lf 9297861658262689251352) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864341) (lf 122609103093823) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103322218715) (lf 828737101985300488) (lf 139103322218715) (lf 139103322218715)) (lf 2105591)) (node (node (lf 99516071190661) (lf 102265050841116) (lf 99516071190661) (lf 99516071190661)) (node (lf 94905178124558541550665754) (lf 860285395295158292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7986815079) (lf 107759387836428) (lf 7986815079) (lf 7986815079)) (lf 3424537)) (node (node (lf 51129505521677) (lf 138550143057966) (lf 51129505521677) (lf 51129505521677)) (node (lf 963883583311200390) (lf 97862910705714) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943823) (lf 97860561813546) (lf 16040943823) (lf 16040943823)) (lf 3293515))) (node (node (node (lf 1613957) (lf 16107044931) (lf 1613957) (lf 1613957)) (node (lf 57727112241161) (lf 16107798640) (lf 57727112241161) (lf 57727112241161)) (node (lf 47834326425623) (lf 1044957722653294666) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018089) (lf 134148204101692) (lf 17249018089) (lf 17249018089))) (node (node (lf 13892722831) (lf 8264961083723387158552) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855654) (lf 74773166522376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103053652125) (lf 8560117987306438590472) (lf 139103053652125) (lf 139103053652125)) (lf 8658067569)) (node (node (lf 5838921751) (lf 136349911810076) (lf 5838921751) (lf 5838921751)) (node (lf 68723570810909) (lf 1044957719029415956) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870068535266164902) (lf 882786895388819476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457321)) (node (node (lf 778273) (lf 136351522422836) (lf 778273) (lf 778273)) (node (lf 120410416439435) (lf 105015708975160) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255348851) (lf 1099005860212703274) (lf 8255348851) (lf 8255348851)) (lf 3424599))) (node (node (node (lf 13355835527) (lf 864770297587630096) (lf 13355835527) (lf 13355835527)) (node (lf 1581231) (lf 138553095848026) (lf 1581231) (lf 1581231)) (node (lf 16711950489) (lf 122610311331932) (lf 16711950489) (lf 16711950489)) (lf 16846315707)) (node (node (lf 1204243) (lf 131951596797976) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 105013292728332) (lf 35737953558553) (lf 35737953558553)) (node (lf 1153045214564941984) (lf 1098953083654602760) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17248952545)) (node (node (lf 10330428896601853558792) (lf 12214255656) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11806492703664705601592) (lf 1004411579695415334) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136355549880548) (lf 828743702544842772) (lf 136355549880548) (lf 136355549880548)) (lf 3473719)) (node (node (lf 1826959) (lf 117659958689846) (lf 1826959) (lf 1826959)) (node (lf 5302181903) (lf 107758515421244) (lf 5302181903) (lf 5302181903)) (node (lf 68727597867123) (lf 8560172053591711318066) (lf 68727597867123) (lf 68727597867123)) (lf 3514795))) (node (node (node (lf 684626317392527492) (lf 113259361976336) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 133602945179827) (lf 1080983771027472474) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003407790235) (lf 882780298318807048) (lf 138003407790235) (lf 138003407790235)) (lf 68726792364093)) (node (node (lf 29138736029715) (lf 837755296490520604) (lf 29138736029715) (lf 29138736029715)) (node (lf 101717107974297) (lf 122608834625548) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990891) (lf 882803388063301644) (lf 1990891) (lf 1990891)) (lf 3326217)) (node (node (lf 10537361555) (lf 14630469672) (lf 10537361555) (lf 10537361555)) (node (lf 1459221259480481796) (lf 107758515421226) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639378441600868452) (lf 1044916484659019796) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3522881)) (node (node (lf 15100813469) (lf 123157785346106) (lf 15100813469) (lf 15100813469)) (node (lf 1513271053890732048) (lf 14966161468) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 16980549861) (lf 1044936275599523896) (lf 16980549861) (lf 16980549861)) (lf 3441009))))) (node (node (node (node (node (lf 90117) (lf 3228021) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 9298086856935755857978) (lf 15100813457) (lf 15100813457)) (node (lf 12470512453668972421186) (lf 1004411581708681284) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147447) (lf 9002893914660080746552) (lf 8121147447) (lf 8121147447))) (node (node (lf 1138699) (lf 138548129792016) (lf 1138699) (lf 1138699)) (node (lf 1089973376486105234) (lf 1117024662674407536) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 9224371956382669815962) (lf 666607514460258312) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1153060609606975708)) (node (node (lf 10182836931263069331474) (lf 6862972507520915324956) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 106115288703129) (lf 127558314950668) (lf 106115288703129) (lf 106115288703129)) (node (lf 7047258181) (lf 101159096745996) (lf 7047258181) (lf 7047258181)) (lf 3293453)) (node (node (lf 14698111123) (lf 113263388508200) (lf 14698111123) (lf 14698111123)) (node (lf 1026932878448541828) (lf 122610311200810) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584210991) (lf 801732000385220646) (lf 7584210991) (lf 7584210991)) (lf 3260741))) (node (node (node (lf 873778601320824964) (lf 3359103) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 88859811084653856798556166) (lf 1008918479602712640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 2007261) (lf 1004413780866187334) (lf 2007261) (lf 2007261)) (node (lf 66528306077753) (lf 1098986069003108412) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1206980094371930116) (lf 112160386908184) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 134702591025331) (lf 860268901815189512) (lf 134702591025331) (lf 134702591025331)) (node (lf 139103053766861) (lf 1098953083654062088) (lf 139103053766861) (lf 139103053766861)) (lf 2056431)) (node (node (lf 12147990677) (lf 9297996768450533867548) (lf 12147990677) (lf 12147990677)) (node (lf 1126004372998078618) (lf 122605479100436) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7986798663) (lf 120953527566348) (lf 7986798663) (lf 7986798663)) (lf 3440925)) (node (node (lf 85837127663781805736280084) (lf 102266661453876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 58829979639883) (lf 1004413779524010034) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856946281) (lf 990893079265738794) (lf 62129856946281) (lf 62129856946281)) (lf 3244369))) (node (node (node (lf 4764803079) (lf 7084234350616960499728) (lf 4764803079) (lf 4764803079)) (node (lf 10994736881380318601250) (lf 123159127523406) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14430134471) (lf 1004423677276291154) (lf 14430134471) (lf 14430134471)) (node (lf 8389615731) (lf 1098987168515063878) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892968591) (lf 9297996766251510611992) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 1004413776705437704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778327) (lf 945830694041911304) (lf 778327) (lf 778327)) (lf 8658034753)) (node (node (lf 12282159239) (lf 7896134290838605381660) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 1099000914557960212) (lf 516155) (lf 516155)) (node (lf 13282196226605860044900) (lf 801722101559345172) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3359023)) (node (node (lf 1319055) (lf 1080976072835465268) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 1004411580903374904) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332403) (lf 8560118010396182773810) (lf 8255332403) (lf 8255332403)) (lf 3440987))) (node (node (node (lf 13745036271623) (lf 98965710602256) (lf 13745036271623) (lf 13745036271623)) (node (lf 1974417) (lf 138554572243056) (lf 1974417) (lf 1974417)) (node (lf 51133398278171) (lf 127558314983528) (lf 51133398278171) (lf 51133398278171)) (lf 2072701)) (node (node (lf 3422740499) (lf 981896879154085912) (lf 3422740499) (lf 3422740499)) (node (lf 35737953542185) (lf 14965620748) (lf 35737953542185) (lf 35737953542185)) (node (lf 942183) (lf 81371108376588) (lf 942183) (lf 942183)) (lf 3219847)) (node (node (lf 101715094446217) (lf 12482723880) (lf 101715094446217) (lf 101715094446217)) (node (lf 565315) (lf 105014501408806) (lf 565315) (lf 565315)) (node (lf 7449960523) (lf 1044916484390223892) (lf 7449960523) (lf 7449960523)) (lf 3440955)) (node (node (lf 4362346525) (lf 1008918478931623990) (lf 4362346525) (lf 4362346525)) (node (lf 999912930287337614) (lf 115455096930364) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724918087124272316468) (lf 8117513246216660074546) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3178857)))) (node (node (node (node (lf 155655) (lf 3375481) (lf 155655) (lf 155655)) (node (lf 352291) (lf 9298276008120105762874) (lf 352291) (lf 352291)) (node (lf 14698602707) (lf 945863680263340100) (lf 14698602707) (lf 14698602707)) (node (lf 16712130803) (lf 945857084065988664) (lf 16712130803) (lf 16712130803))) (node (node (lf 2885804043) (lf 1135019265948090384) (lf 2885804043) (lf 2885804043)) (node (lf 31339638579221) (lf 8265123247394833252438) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725718605853) (lf 8117233999950018412552) (lf 68725718605853) (lf 68725718605853)) (lf 1056887)) (node (node (lf 99516071190675) (lf 98966515908636) (lf 99516071190675) (lf 99516071190675)) (node (lf 1116994424628740248) (lf 134153237331980) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16443580645) (lf 101162317971468) (lf 16443580645) (lf 16443580645)) (lf 3195157)) (node (node (lf 8043618171440365453450) (lf 7084387489496965791790) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027664488512300269574) (lf 14966161450) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449927727) (lf 8560118003799113007142) (lf 7449927727) (lf 7449927727)) (lf 3211591))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298439) (lf 9298167925027583557696) (lf 127005875298439) (lf 127005875298439)) (node (lf 2007189) (lf 1044957722384859206) (lf 2007189) (lf 2007189)) (node (lf 13872528070710259417144) (lf 1044950569250865212) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301723147) (lf 6715425574329711493144) (lf 5301723147) (lf 5301723147)) (node (lf 12416622741) (lf 105012487602184) (lf 12416622741) (lf 12416622741)) (node (lf 15101304989) (lf 8560090965708674318344) (lf 15101304989) (lf 15101304989)) (lf 2023647)) (node (node (lf 1677910035) (lf 8855301932278463594524) (lf 1677910035) (lf 1677910035)) (node (lf 68723839311931) (lf 1004411578487455764) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257863) (lf 134148204101644) (lf 15638257863) (lf 15638257863)) (lf 3408159)) (node (node (lf 87971467575444) (lf 9298023803242437673012) (lf 87971467575444) (lf 87971467575444)) (node (lf 12175328519691862294538) (lf 1044940128856637490) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584194665) (lf 120952453562410) (lf 7584194665) (lf 7584194665)) (lf 3162451))) (node (node (node (lf 4764917767) (lf 6862891436130552741904) (lf 4764917767) (lf 4764917767)) (node (lf 25841409253391) (lf 119861129461846) (lf 25841409253391) (lf 25841409253391)) (node (lf 2040023) (lf 122609640243282) (lf 2040023) (lf 2040023)) (node (lf 8255266907) (lf 1099005860212736104) (lf 8255266907) (lf 8255266907))) (node (node (lf 18143082815497) (lf 9150449835259330035736) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653868811560468630) (lf 1044940126038065160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 1098953083654209544) (lf 1827031) (lf 1827031)) (lf 17249050873)) (node (node (lf 13745439023113) (lf 837765192095219752) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564859) (lf 1004400584578973734) (lf 1564859) (lf 1564859)) (node (lf 136905372803303) (lf 9002812830075578630164) (lf 136905372803303) (lf 136905372803303)) (lf 3227955)) (node (node (lf 1269903) (lf 9297996782744185028662) (lf 1269903) (lf 1269903)) (node (lf 13758972100) (lf 1044940129259290680) (lf 13758972100) (lf 13758972100)) (node (lf 16443662547) (lf 945853783786094642) (lf 16443662547) (lf 16443662547)) (lf 3277149))) (node (node (node (lf 9739988966106397196292) (lf 9297978747454954586128) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 63225878454323) (lf 1117005970976735310) (lf 63225878454323) (lf 63225878454323)) (node (lf 104576584825608357357895706) (lf 134148204101727) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68727732019293)) (node (node (lf 12013707411) (lf 1135019266484961304) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119913) (lf 122607894986764) (lf 66524279119913) (lf 66524279119913)) (node (lf 876579) (lf 1044926379994693644) (lf 876579) (lf 876579)) (lf 3285391)) (node (node (lf 12416393353) (lf 12885426216) (lf 12416393353) (lf 12416393353)) (node (lf 1614019) (lf 105015306240042) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 9002893894868871446548) (lf 16846250187) (lf 16846250187)) (lf 3277117)) (node (node (lf 6509830169) (lf 105565599039546) (lf 6509830169) (lf 6509830169)) (node (lf 7584096335) (lf 122610311200828) (lf 7584096335) (lf 7584096335)) (node (lf 16980549875) (lf 9003001997752602951730) (lf 16980549875) (lf 16980549875)) (lf 3195245)))) (node (node (node (node (lf 548883) (lf 3539321) (lf 548883) (lf 548883)) (node (lf 15369412741) (lf 119859653066816) (lf 15369412741) (lf 15369412741)) (node (lf 1810643) (lf 1044942872669577284) (lf 1810643) (lf 1810643)) (node (lf 16577880247) (lf 1044936275868319800) (lf 16577880247) (lf 16577880247))) (node (node (lf 111061010333835) (lf 85772107743256) (lf 111061010333835) (lf 111061010333835)) (node (lf 64324987412501) (lf 122608700391487) (lf 64324987412501) (lf 64324987412501)) (node (lf 1567320846489067548) (lf 6789149491433807593480) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 974943)) (node (node (lf 12147925139) (lf 100066027552796) (lf 12147925139) (lf 12147925139)) (node (lf 33539064487979) (lf 1004393986301149204) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876165) (lf 127550328635404) (lf 1876165) (lf 1876165)) (lf 3326229)) (node (node (lf 18143888187405) (lf 113261375242286) (lf 18143888187405) (lf 18143888187405)) (node (lf 118211393151111) (lf 860288695843356722) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194343) (lf 1044926379994873894) (lf 16175194343) (lf 16175194343)) (lf 3195211))) (node (node (node (lf 1122437) (lf 10469531676) (lf 1122437) (lf 1122437)) (node (lf 126456052375686) (lf 14362968150) (lf 126456052375686) (lf 126456052375686)) (node (lf 1098999269451923604) (lf 1099000917913403462) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130745) (lf 1098999263142838332) (lf 16712130745) (lf 16712130745))) (node (node (lf 9731956875) (lf 7084369463003828371480) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 860288693024784392) (lf 1499191) (lf 1499191)) (node (lf 16980353229) (lf 7231952413996934955016) (lf 16980353229) (lf 16980353229)) (lf 9445859000902036996286)) (node (node (lf 3691175955) (lf 119857237147676) (lf 3691175955) (lf 3691175955)) (node (lf 35738221977629) (lf 1004423673115541524) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781959) (lf 9002758786880050085908) (lf 16577781959) (lf 16577781959)) (lf 3162407)) (node (node (lf 120956816408724) (lf 119858847760436) (lf 120956816408724) (lf 120956816408724)) (node (lf 129207314784459) (lf 122607492759602) (lf 129207314784459) (lf 129207314784459)) (node (lf 140753663541480) (lf 1098986069003108394) (lf 140753663541480) (lf 140753663541480)) (lf 3293523))) (node (node (node (lf 11208302727) (lf 8264843985735028801552) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 123159932829786) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2040033) (lf 1044956066809110620) (lf 2040033) (lf 2040033)) (lf 16980599003)) (node (node (lf 9731956873) (lf 117657945423896) (lf 9731956873) (lf 9731956873)) (node (lf 31339772813337) (lf 1098983321566609416) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321697) (lf 990866692060708872) (lf 6510321697) (lf 6510321697)) (lf 17249018097)) (node (node (lf 84626873552489231146975240) (lf 112162266054696) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35738222010401) (lf 122606687060006) (lf 35738222010401) (lf 35738222010401)) (node (lf 131957033582820) (lf 7748461254658811691028) (lf 131957033582820) (lf 131957033582820)) (lf 3424565)) (node (node (lf 1564823) (lf 9298023804341949300790) (lf 1564823) (lf 1564823)) (node (lf 1695823) (lf 1099000916973879352) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 1098976173398392882) (lf 16309182643) (lf 16309182643)) (lf 3408225))) (node (node (node (lf 9740061028098951421956) (lf 918839886764048400) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 92487031319405306755432466) (lf 1117010369023246422) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733373595) (lf 801715503818178568) (lf 121510733373595) (lf 121510733373595)) (lf 68727329366109)) (node (node (lf 7748434236364146507923) (lf 9298167903037351002136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 107764957872140) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 127550328487948) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 6107144219) (lf 1671208) (lf 6107144219) (lf 6107144219)) (node (lf 1613893) (lf 12818284586) (lf 1613893) (lf 1613893)) (node (lf 1639371844329750628) (lf 9002920916466635718676) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3408193)) (node (node (lf 10805813401) (lf 9298023806540972556346) (lf 10805813401) (lf 10805813401)) (node (lf 184725470445646) (lf 7248273468) (lf 184725470445646) (lf 184725470445646)) (node (lf 139104933028021) (lf 882806686598266936) (lf 139104933028021) (lf 139104933028021)) (lf 3342701)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 138551351017536) (lf 56628003282983) (lf 56628003282983)) (node (lf 14832787653) (lf 122608700719172) (lf 14832787653) (lf 14832787653)) (node (lf 2039929) (lf 945863679390810172) (lf 2039929) (lf 2039929))) (node (node (lf 9887580933094851559428) (lf 810731499300388888) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325524299797) (lf 115461539487826) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709890977949) (lf 74770817564680) (lf 123709890977949) (lf 123709890977949)) (lf 2105583)) (node (node (lf 10268876933) (lf 918836589034422300) (lf 10268876933) (lf 10268876933)) (node (lf 94905178124558541550600218) (lf 1004400583371014164) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274567) (lf 1098986069003108364) (lf 7047274567) (lf 7047274567)) (lf 3490073)) (node (node (lf 33537050976269) (lf 1008918478394753070) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035941177349128326) (lf 122607492366386) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911055) (lf 882803388063301674) (lf 16040911055) (lf 16040911055)) (lf 3342667))) (node (node (node (lf 1105927) (lf 16912449571) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 16644669560) (lf 57728185999369) (lf 57728185999369)) (node (lf 12618104422856248672326) (lf 111057922941002) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141303956185273) (lf 891820485607211076) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11745222795) (lf 9150404799263056248856) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 122604673794056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9298167940976811278492) (lf 828737105475076104) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8658067553)) (node (node (lf 10268893331) (lf 138548935098396) (lf 10268893331) (lf 10268893331)) (node (lf 11658900734477227950108) (lf 81371108990996) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1908841) (lf 990873288056324116) (lf 1908841) (lf 1908841)) (lf 3162411)) (node (node (lf 221207) (lf 138550545711156) (lf 221207) (lf 221207)) (node (lf 8634058124478226456770) (lf 122607895019576) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7852679251) (lf 134148204101674) (lf 7852679251) (lf 7852679251)) (lf 3490135))) (node (node (node (lf 13355901063) (lf 9664004112) (lf 13355901063) (lf 13355901063)) (node (lf 1433745) (lf 131956428636256) (lf 1433745) (lf 1433745)) (node (lf 136354475983000) (lf 1098999263142862940) (lf 136354475983000) (lf 136354475983000)) (lf 16846250203)) (node (node (lf 1543675923) (lf 136349643374616) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023607) (lf 122605478772748) (lf 66524816023607) (lf 66524816023607)) (node (lf 843877) (lf 81366679191564) (lf 843877) (lf 843877)) (lf 17248952513)) (node (node (lf 10330428900450345598984) (lf 112162400288808) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 96718788228421268288241696) (lf 1004413778718703654) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925227) (lf 9002839851673342902292) (lf 1925227) (lf 1925227)) (lf 3506487)) (node (node (lf 8191210140627507527822) (lf 123157516910646) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644899552838074382) (lf 122608700391484) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727597867061) (lf 882803390747803698) (lf 68727597867061) (lf 68727597867061)) (lf 3162467))) (node (node (node (lf 79174032212100) (lf 119856431841296) (lf 79174032212100) (lf 79174032212100)) (node (lf 133603213615283) (lf 1135026966556016730) (lf 133603213615283) (lf 133603213615283)) (node (lf 9224371956933029675210) (lf 990866690986311688) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 114852675792889672658288700)) (node (node (lf 15944596496389) (lf 864776894657396764) (lf 15944596496389) (lf 15944596496389)) (node (lf 136901614297269) (lf 115461539381260) (lf 136901614297269) (lf 136901614297269)) (node (lf 1089999768121016514) (lf 990889780730806284) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3178765)) (node (node (lf 10537361547) (lf 15033172008) (lf 10537361547) (lf 10537361547)) (node (lf 1459221259480481796) (lf 122608700391466) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1957999) (lf 9003056024455457079316) (lf 1957999) (lf 1957999)) (lf 3547567)) (node (node (lf 10805780625) (lf 131953878499386) (lf 10805780625) (lf 10805780625)) (node (lf 184725470445584) (lf 134153237332028) (lf 184725470445584) (lf 184725470445584)) (node (lf 139104664461493) (lf 101162318004280) (lf 139104664461493) (lf 139104664461493)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3277173) (lf 155653) (lf 155653)) (node (lf 15101075617) (lf 9298140900131284402234) (lf 15101075617) (lf 15101075617)) (node (lf 12470404365078690807826) (lf 909834883244310596) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986896983) (lf 891813888537444408) (lf 7986896983) (lf 7986896983))) (node (node (lf 1006739467) (lf 927853683088670736) (lf 1006739467) (lf 1006739467)) (node (lf 1089973376620322962) (lf 1135039061183922288) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1810525) (lf 6567707497755597504520) (lf 1810525) (lf 1810525)) (lf 140754468946140)) (node (node (lf 10182836929063844724740) (lf 95667980976156) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136902151184537) (lf 12818677772) (lf 136902151184537) (lf 136902151184537)) (node (lf 7852630117) (lf 882806686598234124) (lf 7852630117) (lf 7852630117)) (lf 3326221)) (node (node (lf 12550627467) (lf 123158993305640) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 127556167467050) (lf 1630279) (lf 1630279)) (node (lf 7449960527) (lf 9002812839971183280166) (lf 7449960527) (lf 7449960527)) (lf 3293509))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 1080976073640771648) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1810581) (lf 945864779774967878) (lf 1810581) (lf 1810581)) (node (lf 70926621024313) (lf 990900775847247932) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1171471) (lf 1080947480969150488) (lf 1171471) (lf 1171471)) (node (lf 12148170901) (lf 1004384089891045384) (lf 12148170901) (lf 12148170901)) (node (lf 121510733389981) (lf 801715504489578504) (lf 121510733389981) (lf 121510733389981)) (lf 2056415)) (node (node (lf 12147925125) (lf 105563585773596) (lf 12147925125) (lf 12147925125)) (node (lf 137451705688218) (lf 882810540257738772) (lf 137451705688218) (lf 137451705688218)) (node (lf 6912794663) (lf 1098999263142838284) (lf 6912794663) (lf 6912794663)) (lf 3490077)) (node (node (lf 85837127663781805736280076) (lf 9297996781644673400884) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175328519692063694914) (lf 1004418177570586674) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211053) (lf 1044936275599491114) (lf 7584211053) (lf 7584211053)) (lf 3260753))) (node (node (node (lf 2617368583) (lf 83572547584016) (lf 2617368583) (lf 2617368583)) (node (lf 10994736874783047434250) (lf 131955220676686) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14430036119) (lf 1044950569250971730) (lf 14430036119) (lf 14430036119)) (node (lf 8389615723) (lf 1098989367538319434) (lf 8389615723) (lf 8389615723))) (node (node (lf 1187857) (lf 105563317338136) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 945860934235734024) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778319) (lf 990866690986704904) (lf 778319) (lf 778319)) (lf 8657969249)) (node (node (lf 14429905047) (lf 9298167905236374257692) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 105014500868134) (lf 516151) (lf 516151)) (node (lf 13282160193960349040680) (lf 7231925398996240449556) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3457327)) (node (node (lf 1564833) (lf 1135019268364009524) (lf 1564833) (lf 1564833)) (node (lf 121509793849541) (lf 1004413779926663224) (lf 121509793849541) (lf 121509793849541)) (node (lf 7718199347) (lf 9002839868166017318962) (lf 7718199347) (lf 7718199347)) (lf 3490139))) (node (node (node (lf 22541666164743) (lf 8264952072126085890064) (lf 22541666164743) (lf 22541666164743)) (node (lf 131954281660560) (lf 138555109113976) (lf 131954281660560) (lf 131954281660560)) (node (lf 67626206978123) (lf 1099005865245966440) (lf 67626206978123) (lf 67626206978123)) (lf 68727732084845)) (node (node (lf 5570224147) (lf 1008918476918358040) (lf 5570224147) (lf 5570224147)) (node (lf 35737953542169) (lf 105015306240012) (lf 35737953542169) (lf 35737953542169)) (node (lf 843843) (lf 1098959680723648524) (lf 843843) (lf 843843)) (lf 3227907)) (node (node (lf 10268876937) (lf 112162668757032) (lf 10268876937) (lf 10268876937)) (node (lf 581699) (lf 122606687453222) (lf 581699) (lf 581699)) (node (lf 8255266891) (lf 81371108704276) (lf 8255266891) (lf 8255266891)) (lf 3473723)) (node (node (lf 6509830173) (lf 1117004869988712502) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998050958) (lf 122609640030268) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936101522781798452) (lf 8560235103986494619698) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3211625)))) (node (node (node (node (lf 155659) (lf 3424633) (lf 155659) (lf 155659)) (node (lf 417827) (lf 13691781184) (lf 417827) (lf 417827)) (node (lf 16309248211) (lf 1004418178778546244) (lf 16309248211) (lf 16309248211)) (node (lf 16712130791) (lf 8560280143281303289912) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033517067) (lf 702645107438092312) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864371) (lf 122605479125012) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725987057693) (lf 8559955857719852957704) (lf 68725987057693) (lf 68725987057693)) (lf 1056863)) (node (node (lf 10268876947) (lf 918833290499489820) (lf 10268876947) (lf 10268876947)) (node (lf 1116998273120780440) (lf 134148203995148) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15638241477) (lf 107756703416332) (lf 15638241477) (lf 15638241477)) (lf 3227925)) (node (node (lf 1286173) (lf 9297996778346138517550) (lf 1286173) (lf 1286173)) (node (lf 12027736546106338197510) (lf 134153237332010) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449731119) (lf 828753598149492774) (lf 7449731119) (lf 7449731119)) (lf 3227975))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 100067236438150) (lf 9298239982621621616704) (lf 100067236438150) (lf 100067236438150)) (node (lf 16443482309) (lf 108858899685446) (lf 16443482309) (lf 16443482309)) (node (lf 13872528070710125199416) (lf 115455969345596) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3154239495) (lf 7084360455804573614104) (lf 3154239495) (lf 3154239495)) (node (lf 16443187381) (lf 122604673646600) (lf 16443187381) (lf 16443187381)) (node (lf 139103322218701) (lf 801715507710803976) (lf 139103322218701) (lf 139103322218701)) (lf 2023615)) (node (node (lf 1677910023) (lf 9298023790048298139676) (lf 1677910023) (lf 1677910023)) (node (lf 33539064504349) (lf 1004413777510744084) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638257831) (lf 747678906030800916) (lf 15638257831) (lf 15638257831)) (lf 3440927)) (node (node (lf 990879889489084564) (lf 13691682868) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 120410416455883) (lf 1044957721042681906) (lf 120410416455883) (lf 120410416455883)) (node (lf 13577380161132323242088) (lf 127550328635434) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3195219))) (node (node (node (lf 4765048839) (lf 7084252365015470014480) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 123159664394326) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761433) (lf 1098993765584724050) (lf 1761433) (lf 1761433)) (lf 8255135803)) (node (node (lf 1140957193) (lf 9298023787849274884120) (lf 1140957193) (lf 1140957193)) (node (lf 1515577) (lf 1044957718224109576) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 882780301003620360) (lf 1827023) (lf 1827023)) (lf 17249050865)) (node (node (lf 18143619751945) (lf 819754091852234792) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564855) (lf 860288695038050342) (lf 1564855) (lf 1564855)) (node (lf 136905372803301) (lf 828743699323617300) (lf 136905372803301) (lf 136905372803301)) (lf 3277107)) (node (node (lf 1564827) (lf 105565330604086) (lf 1564827) (lf 1564827)) (node (lf 14765629642) (lf 105015709368376) (lf 14765629642) (lf 14765629642)) (node (lf 16443662515) (lf 990889780730888242) (lf 16443662515) (lf 16443662515)) (lf 3293533))) (node (node (node (lf 9740061023700435124228) (lf 102264245534736) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 92484965266054652776169490) (lf 1135020369486250062) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121510733439179) (lf 134155384815724) (lf 121510733439179) (lf 121510733439179)) (lf 70926889558125)) (node (node (lf 12013723795) (lf 8265123213309972791320) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119897) (lf 12818284556) (lf 66524279119897) (lf 66524279119897)) (node (lf 106994141370981130044981282) (lf 1098969576328445964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293443)) (node (node (lf 6789122479188201341064) (lf 112163071459368) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1630403) (lf 122607492284458) (lf 1630403) (lf 1630403)) (node (lf 137454927306954) (lf 891794097328144404) (lf 137454927306954) (lf 137454927306954)) (lf 3326269)) (node (node (lf 4362346513) (lf 918839889582620730) (lf 4362346513) (lf 4362346513)) (node (lf 6510206993) (lf 127550328660028) (lf 6510206993) (lf 6510206993)) (node (lf 139104664576181) (lf 1044932977333436466) (lf 139104664576181) (lf 139104664576181)) (lf 3244397)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15302295684) (lf 123158187999296) (lf 15302295684) (lf 15302295684)) (node (lf 1728709) (lf 1044957722250641476) (lf 1728709) (lf 1728709)) (node (lf 16577781975) (lf 9003056044246666379320) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944059559947) (lf 8043483061248158040088) (lf 15944059559947) (lf 15944059559947)) (node (lf 33538930286613) (lf 107764958093380) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101305051) (lf 747672308961034248) (lf 15101305051) (lf 15101305051)) (lf 115457138689183988937637950)) (node (node (lf 99516339658901) (lf 9297978754052024352796) (lf 99516339658901) (lf 99516339658901)) (node (lf 32439015923739) (lf 105013292908564) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892455) (lf 7248248844) (lf 1892455) (lf 1892455)) (lf 3375385)) (node (node (lf 33537319477269) (lf 123156980039726) (lf 33537319477269) (lf 33537319477269)) (node (lf 127007486173319) (lf 1004403883919212594) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194319) (lf 91266713354278) (lf 16175194319) (lf 16175194319)) (lf 3244363))) (node (node (node (lf 13221568645) (lf 1671363) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174537) (lf 14631403610) (lf 31338833174537) (lf 31338833174537)) (node (lf 1761367) (lf 1004418179181199434) (lf 1761367) (lf 1761367)) (node (lf 16712114409) (lf 127550597431356) (lf 16712114409) (lf 16712114409))) (node (node (lf 9731956871) (lf 100065759117336) (lf 9731956871) (lf 9731956871)) (node (lf 31339772796967) (lf 74771019038728) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832738461) (lf 7748461248061741924360) (lf 14832738461) (lf 14832738461)) (lf 2105473)) (node (node (lf 5838659603) (lf 123155772080156) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311925) (lf 1044940126843371540) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781927) (lf 828743699055067156) (lf 16577781927) (lf 16577781927)) (lf 3211559)) (node (node (lf 120957017759892) (lf 123157382692916) (lf 120957017759892) (lf 120957017759892)) (node (lf 120410282221707) (lf 1098976173398679602) (lf 120410282221707) (lf 120410282221707)) (node (lf 1990771) (lf 1098989367538040874) (lf 1990771) (lf 1990771)) (lf 3342675))) (node (node (node (lf 13355786375) (lf 819734300642836496) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 131956025983066) (lf 16040452263) (lf 16040452263)) (node (lf 1843353) (lf 1044957723861254236) (lf 1843353) (lf 1843353)) (lf 16980598971)) (node (node (lf 10805715081) (lf 119856968712216) (lf 10805715081) (lf 10805715081)) (node (lf 66524279136309) (lf 1098953083654496264) (lf 66524279136309) (lf 66524279136309)) (node (lf 12987084341976450695200) (lf 1044909887589253128) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17249018081)) (node (node (lf 10330320810210796666888) (lf 837769590141796392) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 70922862567481) (lf 882810541465698342) (lf 70922862567481) (lf 70922862567481)) (node (lf 136355080093924) (lf 8117396136133673811988) (lf 136355080093924) (lf 136355080093924)) (lf 3359031)) (node (node (lf 1826967) (lf 13691699254) (lf 1826967) (lf 1826967)) (node (lf 5302214727) (lf 107756703440956) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056519836713138) (lf 7748515314347014651954) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3440993))) (node (node (node (lf 84122371432583) (lf 8265006115321614434320) (lf 84122371432583) (lf 84122371432583)) (node (lf 102816619602099) (lf 1135024767532761174) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003407855819) (lf 828737101985054728) (lf 138003407855819) (lf 138003407855819)) (lf 68727329366077)) (node (node (lf 1220629) (lf 9298275989428408090648) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 107758515421196) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925351) (lf 134148203560972) (lf 1925351) (lf 1925351)) (lf 3227913)) (node (node (lf 6107127819) (lf 13825065000) (lf 6107127819) (lf 6107127819)) (node (lf 178127595151426) (lf 14965768234) (lf 178127595151426) (lf 178127595151426)) (node (lf 1639378441600868458) (lf 990873289130475540) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3440961)) (node (node (lf 10805813393) (lf 13691732026) (lf 10805813393) (lf 10805813393)) (node (lf 184724396556304) (lf 12818677820) (lf 184724396556304) (lf 184724396556304)) (node (lf 136905641205941) (lf 891813885987225656) (lf 136905641205941) (lf 136905641205941)) (lf 3211631)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 30239321546759) (lf 927853686309896256) (lf 30239321546759) (lf 30239321546759)) (node (lf 16443482323) (lf 1098986074036666436) (lf 16443482323) (lf 16443482323)) (node (lf 66528440393833) (lf 990899676335603772) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1206973497100812292) (lf 819738698689347608) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11363464596172608782356) (lf 127558314950719) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14832853197) (lf 882780298319052808) (lf 14832853197) (lf 14832853197)) (lf 2105567)) (node (node (lf 12147957909) (lf 8264979100320919928860) (lf 12147957909) (lf 12147957909)) (node (lf 138001260109979) (lf 860288693830090772) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047274535) (lf 1098987168514752524) (lf 7047274535) (lf 7047274535)) (lf 3522841)) (node (node (lf 51129237020685) (lf 6863008549512073887796) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575395639430) (lf 882810542271004722) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040714415) (lf 1098976173398310954) (lf 16040714415) (lf 16040714415)) (lf 3490127))) (node (node (node (lf 1006706695) (lf 16912449603) (lf 1006706695) (lf 1006706695)) (node (lf 1333096278779019272) (lf 16913105020) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 12617996332616565440534) (lf 122609103372362) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249018041) (lf 1044942872938086468) (lf 17249018041) (lf 17249018041))) (node (node (lf 13892706443) (lf 9297978751853001097240) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 882780300131205128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 9002839845076273135624) (lf 1826911) (lf 1826911)) (lf 8658067521)) (node (node (lf 10268893319) (lf 981896879422521372) (lf 10268893319) (lf 10268893319)) (node (lf 11658900736126696718364) (lf 122605479493652) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 62129454243881) (lf 81371108556820) (lf 62129454243881) (lf 62129454243881)) (lf 3244331)) (node (node (lf 86441664369572614215221262) (lf 963882482523619380) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8043708269824413548682) (lf 882810542673657912) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679219) (lf 828760191998033970) (lf 7852679219) (lf 7852679219)) (lf 3539287))) (node (node (node (lf 13356032135) (lf 112159850037264) (lf 13356032135) (lf 13356032135)) (node (lf 1974447) (lf 136354475212896) (lf 1974447) (lf 1974447)) (node (lf 1794139) (lf 1099000919389798492) (lf 1794139) (lf 1794139)) (lf 16846250171)) (node (node (lf 1812111379) (lf 138548666662936) (lf 1812111379) (lf 1812111379)) (node (lf 31339772715033) (lf 105014500835340) (lf 31339772715033) (lf 31339772715033)) (node (lf 876645) (lf 801722100888010764) (lf 876645) (lf 876645)) (lf 17248821441)) (node (node (lf 10330428900450345582600) (lf 1116992771199516712) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11806492703664705601568) (lf 1004418176765280294) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449976939) (lf 882786895388966932) (lf 7449976939) (lf 7449976939)) (lf 3522871)) (node (node (lf 1318945) (lf 131953610063926) (lf 1318945) (lf 1318945)) (node (lf 131405532717255) (lf 122608834625596) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250681444) (lf 9002893911361545863218) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3195235))) (node (node (node (lf 83572078723204) (lf 123154966773776) (lf 83572078723204) (lf 83572078723204)) (node (lf 837769598330101906) (lf 1080987069562355808) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 8191345281055680184474) (lf 1044909887320064008) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 114852675792889672121417788)) (node (node (lf 29139004497941) (lf 10469310492) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288719513) (lf 122609640030220) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876069) (lf 1044932977064558604) (lf 1876069) (lf 1876069)) (lf 3195149)) (node (node (lf 12550643867) (lf 16107044904) (lf 12550643867) (lf 12550643867)) (node (lf 1459221259480481796) (lf 122608834625578) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211051) (lf 1098959680724369428) (lf 7584211051) (lf 7584211051)) (lf 3178821)) (node (node (lf 12953329817) (lf 138550948364346) (lf 12953329817) (lf 12953329817)) (node (lf 1728595) (lf 134148203995196) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 1098979471933276216) (lf 16980549813) (lf 16980549813)) (lf 3539313))))) (node (node (node (node (node (lf 548869) (lf 3309941) (lf 548869) (lf 548869)) (node (lf 8265006124671490523280) (lf 9298167921729048674362) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12470512451469747699730) (lf 1004413780731969604) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986798647) (lf 909828287046959160) (lf 7986798647) (lf 7986798647))) (node (node (lf 2885787659) (lf 1008918476381487120) (lf 2885787659) (lf 2885787659)) (node (lf 1482805) (lf 8265105228598277226574) (lf 1482805) (lf 1482805)) (node (lf 68725987057755) (lf 6789068426640514777096) (lf 68725987057755) (lf 68725987057755)) (lf 139105000128732)) (node (node (lf 10182836931262867980292) (lf 6862999529118679597084) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 864792845495992472) (lf 7248535564) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7315693637) (lf 990893079265738764) (lf 7315693637) (lf 7315693637)) (lf 3490065)) (node (node (lf 14698111115) (lf 136353133035560) (lf 14698111115) (lf 14698111115)) (node (lf 56630687883271) (lf 127558314950698) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449960495) (lf 828753594928267302) (lf 7449960495) (lf 7449960495)) (lf 3342661))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 1117004870659801152) (lf 100617059360903) (lf 100617059360903)) (node (lf 2007237) (lf 1004418178912763974) (lf 2007237) (lf 2007237)) (node (lf 13872528070710259515448) (lf 1044943972181000252) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3154255887) (lf 1116976278524985368) (lf 3154255887) (lf 3154255887)) (node (lf 16443154611) (lf 860278797419986952) (lf 16443154611) (lf 16443154611)) (node (lf 15101305037) (lf 7231925392399170682888) (lf 15101305037) (lf 15101305037)) (lf 2056383)) (node (node (lf 6641530511650192507012) (lf 918839887569354780) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738222026805) (lf 882786897200971796) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040927463) (lf 127550597431308) (lf 16040927463) (lf 16040927463)) (lf 3522845)) (node (node (lf 121506572230805) (lf 105565196386356) (lf 121506572230805) (lf 121506572230805)) (node (lf 12175256455500754599946) (lf 1004423675128807474) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211049) (lf 101162317971498) (lf 7584211049) (lf 7584211049)) (lf 3293521))) (node (node (node (lf 4764852231) (lf 8264825971336519286800) (lf 4764852231) (lf 4764852231)) (node (lf 10994736881380117200906) (lf 136353267253326) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 9076798001593970114710) (lf 1044957723190165586) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 1044956067077619804) (lf 8389615707) (lf 8389615707))) (node (node (lf 1140973581) (lf 918839887300919320) (lf 1140973581) (lf 1140973581)) (node (lf 9076653869361651925142) (lf 1004418174752014344) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843423) (lf 1044909887320457224) (lf 1843423) (lf 1843423)) (lf 8657969217)) (node (node (lf 7896026202252887867526) (lf 9298239962830412316700) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516143) (lf 122606686912550) (lf 516143) (lf 516143)) (node (lf 13282196222757368004648) (lf 7748434233061047418900) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3522863)) (node (node (lf 1826977) (lf 8265069185507607035956) (lf 1826977) (lf 1826977)) (node (lf 120960038027460) (lf 1004418177973239864) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577896691) (lf 882803388063383602) (lf 16577896691) (lf 16577896691)) (lf 3539291))) (node (node (node (lf 22541666230281) (lf 100065222246416) (lf 22541666230281) (lf 22541666230281)) (node (lf 1466419) (lf 981897982155374670) (lf 1466419) (lf 1466419)) (node (lf 67626072694811) (lf 1099005860212703327) (lf 67626072694811) (lf 67626072694811)) (lf 68727732084829)) (node (node (lf 3422773267) (lf 1080976070956417048) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023605) (lf 122607492284428) (lf 66524816023605) (lf 66524816023605)) (node (lf 843811) (lf 828753594659684364) (lf 843811) (lf 843811)) (lf 3252619)) (node (node (lf 12416393365) (lf 1008908577555300392) (lf 12416393365) (lf 12416393365)) (node (lf 614467) (lf 1098983323579875366) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 1098959680723976212) (lf 7181262891) (lf 7181262891)) (lf 3506491)) (node (node (lf 2214797329) (lf 8265105215404137693238) (lf 2214797329) (lf 2214797329)) (node (lf 1071978770998018190) (lf 120959097602108) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936103172250566708) (lf 945853785531105330) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3309929)))) (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 1482885) (lf 113262583201856) (lf 1482885) (lf 1482885)) (node (lf 14698569875) (lf 990899676537126980) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 990893080339775544) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624270987) (lf 6862891440528599253016) (lf 13624270987) (lf 13624270987)) (node (lf 33538661834773) (lf 105013293342740) (lf 33538661834773) (lf 33538661834773)) (node (lf 1567320846489067610) (lf 666607518889443336) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 1007735)) (node (node (lf 99516339626131) (lf 9297969746852769595420) (lf 99516339626131) (lf 99516339626131)) (node (lf 1116998273120764056) (lf 134155384815628) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1908965) (lf 115454224334860) (lf 1908965) (lf 1908965)) (lf 3277077)) (node (node (lf 15944730714125) (lf 105564793733166) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736550504384708614) (lf 134148203995178) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110620845065368920025317422) (lf 882796790993616934) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3260743))) (node (node (node (lf 4630683653) (lf 83567380332568) (lf 4630683653) (lf 4630683653)) (node (lf 126456052433063) (lf 9298276011418640646208) (lf 126456052433063) (lf 126456052433063)) (node (lf 14832672917) (lf 122608834936902) (lf 14832672917) (lf 14832672917)) (node (lf 16712130793) (lf 1044956066809086012) (lf 16712130793) (lf 16712130793))) (node (node (lf 5301723143) (lf 98966247473176) (lf 5301723143) (lf 5301723143)) (node (lf 16443154581) (lf 860285394489851912) (lf 16443154581) (lf 16443154581)) (node (lf 123709890863261) (lf 9002812823478508863496) (lf 123709890863261) (lf 123709890863261)) (lf 1958111)) (node (node (lf 3691192343) (lf 13691486236) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860085) (lf 945837291984273428) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911047) (lf 8117315071340380995604) (lf 16040911047) (lf 16040911047)) (lf 3490079)) (node (node (lf 990879889489084564) (lf 113261777895476) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129206509478091) (lf 97863783145522) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194345) (lf 134148203708458) (lf 16175194345) (lf 16175194345)) (lf 3227987))) (node (node (node (lf 9597689991) (lf 85771570872336) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 131955757547606) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711950551) (lf 1099000918718709842) (lf 16711950551) (lf 16711950551)) (lf 16980599027)) (node (node (lf 2214731789) (lf 13691453464) (lf 2214731789) (lf 2214731789)) (node (lf 35737953558581) (lf 105012488142856) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843297) (lf 9002893888271801679880) (lf 1843297) (lf 1843297)) (lf 17249050849)) (node (node (lf 31337759285257) (lf 864790088797028392) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 1004403883113906214) (lf 1564847) (lf 1564847)) (node (lf 1117024664621465828) (lf 7231952420594004721684) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309875)) (node (node (lf 1826971) (lf 918839889314185270) (lf 1826971) (lf 1826971)) (node (lf 120960038027460) (lf 122607895412792) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577880243) (lf 1044932977064640562) (lf 16577880243) (lf 16577880243)) (lf 3318163))) (node (node (node (lf 9740061028098481635332) (lf 918836588229115920) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 92487031319406406334308386) (lf 981902380201885782) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 138003542139091) (lf 666607512983797768) (lf 138003542139091) (lf 138003542139091)) (lf 70926889558109)) (node (node (lf 12013756563) (lf 9298140881439586730008) (lf 12013756563) (lf 12013756563)) (node (lf 35737953443865) (lf 6375833612) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892581) (lf 4026875916) (lf 1892581) (lf 1892581)) (lf 3318163)) (node (node (lf 1269787) (lf 1116998268757737512) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 105015708942378) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314408036) (lf 9002902902068126203924) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3350935)) (node (node (lf 6509830161) (lf 8265006138411358617658) (lf 6509830161) (lf 6509830161)) (node (lf 7583948817) (lf 127556167467068) (lf 7583948817) (lf 7583948817)) (node (lf 16443662517) (lf 9003056040948131495986) (lf 16443662517) (lf 16443662517)) (lf 3260781)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 131954281152576) (lf 1368103) (lf 1368103)) (node (lf 2007251) (lf 107764958199876) (lf 2007251) (lf 2007251)) (node (lf 16577781943) (lf 1098979471933669432) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944059559941) (lf 8264843990133075312664) (lf 15944059559941) (lf 15944059559941)) (node (lf 64325524332597) (lf 122608834625599) (lf 64325524332597) (lf 64325524332597)) (node (lf 123709890977997) (lf 801715503818424328) (lf 123709890977997) (lf 123709890977997)) (lf 2105595)) (node (node (lf 10537345173) (lf 7084387479601361141788) (lf 10537345173) (lf 10537345173)) (node (lf 67623924949035) (lf 122605478952980) (lf 67623924949035) (lf 67623924949035)) (node (lf 7449944167) (lf 134148203708428) (lf 7449944167) (lf 7449944167)) (lf 3408153)) (node (node (lf 51129505521685) (lf 131953073193006) (lf 51129505521685) (lf 51129505521685)) (node (lf 1035945575865442498) (lf 97860763222066) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194287) (lf 891803992932794406) (lf 16175194287) (lf 16175194287)) (lf 3260747))) (node (node (node (lf 1220741) (lf 16107044899) (lf 1220741) (lf 1220741)) (node (lf 57728185999399) (lf 15034056800) (lf 57728185999399) (lf 57728185999399)) (node (lf 65426781003847) (lf 1044946171204460618) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114361) (lf 1099005860212703292) (lf 16712114361) (lf 16712114361))) (node (node (lf 11745239183) (lf 918834389742698520) (lf 11745239183) (lf 11745239183)) (node (lf 30239992635415) (lf 105012487749640) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353181) (lf 8117396129536604045320) (lf 16980353181) (lf 16980353181)) (lf 8658067577)) (node (node (lf 5838659591) (lf 131951865233436) (lf 5838659591) (lf 5838659591)) (node (lf 68723839311901) (lf 1044916484390510612) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 81367887331348) (lf 15503777959) (lf 15503777959)) (lf 3424553)) (node (node (lf 270359) (lf 131953475846196) (lf 270359) (lf 270359)) (node (lf 129207314800843) (lf 1099000916571226162) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986913395) (lf 127550597431338) (lf 7986913395) (lf 7986913395)) (lf 3359063))) (node (node (node (lf 11208351879) (lf 837748699420753936) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 136354072559706) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2039961) (lf 120953527591004) (lf 2039961) (lf 2039961)) (lf 16846315739)) (node (node (lf 87970662170760) (lf 123155503644696) (lf 87970662170760) (lf 87970662170760)) (node (lf 35737953558569) (lf 1099000913752653832) (lf 35737953558569) (lf 35737953558569)) (node (lf 17248821469) (lf 9003056017858387312648) (lf 17248821469) (lf 17248821469)) (lf 17249018049)) (node (node (lf 10330428900450345598996) (lf 864791188308672552) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11806208975238779568160) (lf 1004410480183771174) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136355549880550) (lf 8560117993903508357140) (lf 136355549880550) (lf 136355549880550)) (lf 3424567)) (node (node (lf 1564815) (lf 113261912113206) (lf 1564815) (lf 1564815)) (node (lf 7449731143) (lf 107764957872188) (lf 7449731143) (lf 7449731143)) (node (lf 2007157) (lf 8117450195821876772914) (lf 2007157) (lf 2007157)) (lf 3490145))) (node (node (node (lf 84122371432581) (lf 13691387920) (lf 84122371432581) (lf 84122371432581)) (node (lf 100617462112403) (lf 1008926176989413466) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410684874907) (lf 74770817318920) (lf 120410684874907) (lf 120410684874907)) (lf 68727329235005)) (node (node (lf 15944596496403) (lf 819740897712603164) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115288719541) (lf 122608700391436) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990887) (lf 97860561813516) (lf 1990887) (lf 1990887)) (lf 3293449)) (node (node (lf 6107389979) (lf 14362001448) (lf 6107389979) (lf 6107389979)) (node (lf 178125514752004) (lf 107764957872170) (lf 178125514752004) (lf 178125514752004)) (node (lf 1639378441399517284) (lf 9003001981259928535060) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3506497)) (node (node (lf 12953329821) (lf 113262180548666) (lf 12953329821) (lf 12953329821)) (node (lf 184725470298128) (lf 7248535612) (lf 184725470298128) (lf 184725470298128)) (node (lf 16712114357) (lf 990893079265771576) (lf 16712114357) (lf 16712114357)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 963882483328925760) (lf 56628540153895) (lf 56628540153895)) (node (lf 16443400389) (lf 1098986069003329604) (lf 16443400389) (lf 16443400389)) (node (lf 66528440295481) (lf 1044942872669356092) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1206980094371930122) (lf 864774695634141208) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12416622771) (lf 134153237332063) (lf 12416622771) (lf 12416622771)) (node (lf 16980353243) (lf 1044909887320309768) (lf 16980353243) (lf 16980353243)) (lf 2105535)) (node (node (lf 99516339626117) (lf 8855274910680699322396) (lf 99516339626117) (lf 99516339626117)) (node (lf 104466155454618) (lf 1004403881905946644) (lf 104466155454618) (lf 104466155454618)) (node (lf 7449927751) (lf 1098989367538040844) (lf 7449927751) (lf 7449927751)) (lf 3375389)) (node (node (lf 51131384569877) (lf 7084369478396991160372) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466157489704943750) (lf 1004410480989077554) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855513644349823500462) (lf 101159096746026) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178833))) (node (node (node (lf 1543577607) (lf 5756068777307456864272) (lf 1543577607) (lf 1543577607)) (node (lf 1333122668064743462) (lf 117661569302606) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 12618104422856248672278) (lf 1099000918181838922) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712016057) (lf 9003056050843736145988) (lf 16712016057) (lf 16712016057))) (node (node (lf 11745222791) (lf 7084387477402337886232) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 1004410478170505224) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 882780298319200264) (lf 794719) (lf 794719)) (lf 8658034801)) (node (node (lf 12282175639) (lf 1008918477186793500) (lf 12282175639) (lf 12282175639)) (node (lf 1564735) (lf 1098983322371915796) (lf 1564735) (lf 1564735)) (node (lf 66527500754985) (lf 1098959680723828756) (lf 66527500754985) (lf 66527500754985)) (lf 3260715)) (node (node (lf 1319067) (lf 981896881033134132) (lf 1319067) (lf 1319067)) (node (lf 8634004080183119200394) (lf 882806688410271800) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986896947) (lf 7231952437086679138354) (lf 7986896947) (lf 7986896947)) (lf 3359067))) (node (node (node (lf 7305658333200028598407) (lf 1008885487810969616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1581201) (lf 138553498501216) (lf 1581201) (lf 1581201)) (node (lf 51133398278219) (lf 127556167499880) (lf 51133398278219) (lf 51133398278219)) (lf 16846119099)) (node (node (lf 3422724115) (lf 927853683625541656) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136297) (lf 122606686879756) (lf 66524279136297) (lf 66524279136297)) (node (lf 942181) (lf 828743699054886924) (lf 942181) (lf 942181)) (lf 3162371)) (node (node (lf 10268893321) (lf 1135007169977434152) (lf 10268893321) (lf 10268893321)) (node (lf 11806492703664705568800) (lf 1004423674323501094) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742795) (lf 891794094777925652) (lf 7315742795) (lf 7315742795)) (lf 3359035)) (node (node (lf 2214830105) (lf 136351656640566) (lf 2214830105) (lf 2214830105)) (node (lf 113813078204559) (lf 122609103093820) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187077582389300) (lf 891810590002561074) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3309923))) (node (node (node (lf 83572548509830) (lf 131951059927056) (lf 83572548509830) (lf 83572548509830)) (node (lf 1089973376620331187) (lf 1117015866581385312) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 9224371956933029675162) (lf 74774038544392) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153060609606975708)) (node (node (lf 29139004465157) (lf 1008892084880736284) (lf 29139004465157) (lf 29139004465157)) (node (lf 136902151184567) (lf 122610311200780) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315726437) (lf 97863783038988) (lf 7315726437) (lf 7315726437)) (lf 3244301)) (node (node (lf 14698127515) (lf 16643981352) (lf 14698127515) (lf 14698127515)) (node (lf 15369609413) (lf 122609103093802) (lf 15369609413) (lf 15369609413)) (node (lf 7584211047) (lf 828753594659717158) (lf 7584211047) (lf 7584211047)) (lf 3195205)) (node (node (lf 15100813465) (lf 1008918479200059450) (lf 15100813465) (lf 15100813465)) (node (lf 63228026216531) (lf 134155384815676) (lf 63228026216531) (lf 63228026216531)) (node (lf 9298276040563618513076) (lf 8560172056890246201400) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3178869))))))
set_option maxRecDepth 524288 in
private def p25971 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6f2378c7290379005637880148ddb1bb400a46e98dd20052372c6e500291b7e36f801486330d0c18c431b86860c6a234c4c108d110ee261843a887f130c21f443d898610f2220c4c308810f6e26283da874f0d9c1d343ab86ce0eaa1d2c367074910261b4840889ab12fc26a4f2b83e23caa040c4c901010d861a483609e1f0d2c7874ea98d923aa2776c5671dd93ade1b78eb69d83174c7604e7b86c639ea753c3431d4d3a7e1b28e9e8e670d2c3994257869e095a1f4c4cd07d10e0e1b5838288f7132423d43c386de0f0a1dec36f07790eee1b783ba87c713341f143e1899a0f821f3c4cd07cd0b161a682c485930d3416442cb869a0b2a190c34b06410c7e1a5831e88230dc4208439d86da0e72223c4cb088d0b0e1a682c2858f0d34163439f86da0e7a1cdc36d07350e5e1b6839687330db41cc43bf86de0efa1e0c36f07813d3e2ca8e5889071324241447f899211fa23ec4c908f9120626484809cab0dbc72a44d9898e1362796c36d1e593b1e2888ec69cff0d3473f4f1780623c5c0934f4d81be09c476781068e33203c38c4eb98a6e3ae2395c72b03793d2e017837c9e93041c7a3cee106f93d16070837a9e8713dc2ff4737901e1cda7a0c75b0f771f643dd4757901e1d5a79fc17d03553cf6116822f002e3cee27782149e73178c79bc37d1e6b1e144034f3381be0dea798c711100d3cbe29a852d0c813cb602e8537073d02fe05f80bb00453cae25f86c909a93c367958f0d11420b644ac4f0d85de3c32795c8c5139a0b744b54f29830e02cc0ed47278ef61c9a697c1f11a5d3c9e0fd816c9e4b14b42aa4f238b26164427d4f21869a04fc1614c8d8faa2036407880c9917322c646889f05b62272646c2f305c2255a645c2f505be0bc44594c7b998e31f40cd8c8c92bb257463d819f034231ba63dcc8b033631ea78fc52d0aa125766448c77033a33121bdc363005e0414770837a9177257445d4f1d8d9a1a026c8c8db00ce2202697c4bf0d921354755835c99d334bc674819b1b210c8e1a583229e3706fc0e4816c93a300cc029807892bb274417782d912b927464b782dd13a13c660e381d502d922ee45d88a705ae232a78bc01f00f13c5602982329e2714d429886b284e308341384f1183e605b2787c65506450d8636883609e1b22d416b88c48def1f9c3e786f69e170b2409f814300f93c26296822e9e0f0d240fe83609e0b029c129432586960c92781c34b0caa0c92780c17d03613bfe35b85db0cf53bf67798ef89df7140c2a34ef98416021c1234ef78a060dea77ac5610416021c76982471de739a437d4ef1806e049a53cca79150a121c53e4e6786ce159c7338eec86f300b41bc4eef869617242e683209ddb082c04682468dc3141c2b083630416021c01686e08f0b1f3c3c24eeb8a2600e410a4ee98a2217fa388c7cf0e213b9e2d885af0d653b9617a85e29dc70d8c0ce8e7b1d4a3b863c387138ede1c4a76fc4f509ee198272dc5371cb53b761a486dd040a0d8276dc6dd09b13b6636886849daf1af41ad4ec7855e3b1a76ac36306f3141c1bc4ed3810e3a52749c5051d253b462de80df020a09c4767c7490e113b3632786cb0d653b2e1b684cd09960e7a31dc6310c761aca3a4c8150e913b261558ec7806e0852762c1fb1d8702e406b4ec181e2104215dc34505753afe014837900d63af6379877e9d530d047544ebb80520de275cc05d04ab09541184eb782fe05ec1de488587e20fac4424eb58ee21d0e41287429d6707140eb80d69d631f4c390c81d0e41193e328864f09f53abe1a483609d5b05cc23543e5899a030c1f24eab8eee1f5e3ec87d69d5307c41af4ea78c9a05dc18c41b58be21a0a0d9c1b3037e06d2747c4ed1d1e15da752c2931d47037c0834ea185de0b744e74e9f8a4a01341c746f3902e1bca74ec6550d653a6e366867e9d3316ac26e4e978ce615da74ac0250fdb033404e46e78f0216ac37387ed0ae50dd61b183749d2719d42bb4e9189da3a3e3f488150fb53a3633985e49d17157c2b9437d86c60df2744c5610ae53a1e0a481049d0b0de42bb8e838f023a0640487ec9cfb19d42f2473b9cfa1cea375c6eb100a1792370c2470e761b843be837c9cff18640a282c68f231e4473ec8150ef939ee284802f06f939e62e8865f050539de07081069ceb07940de84d50e5220943e84e7386d216ec07084088e1f1fdc3874e71833a028a408c1310c02056c31586398e361f644084579868a04bc30182bd0c561d54412880a8103194c23f407f8102005c03f45758c5e18e435944dd8af213742ba4e6b8abe15da399c65d06411a262a38e6b0e650f962ce83e48d0f1a1c34b86889cdf13341f247998f321cea736c8150f211e2637087889cd720543f14e69902a1cea3c5c78b0f251ec637587b0800f001c00087e58a360e32371c6e30fc91d36375874c8f171b8c3c54e6787521bbc3a04e658f221e6640a87e88e6b205c39a46ef8dde1e62731c8150e6539863f686e71006179272fc74b0e7b202439e4e5d8a3a151a09ec1430282008a09dc13d0276008a72dc05d0465396626483ad07c920663af882510310d761a0835c9caf395c17382cf05c6257272bce5713a20b444b74e5785aa0bac4ab4e5582f605fc1e04e538386072c0d84e519bf216ac6fd4e4f946e0fc443b437786c60dda726c1f106b5) (q (ReplayFast.packedGroup 6 0x414601985110429413e1a5834d04fe09f4279904d80360852825c34d069e4126029822c901f0cd44075047868619243ee5045a08a269c19589a2a08b0cbc19a89ea8eab1d543b850438ef21a5281fd03f2083410452183ef10f941061f883eb10f140fe43f8a4507da296a81ec90b13760cc44d145cf8ba2173a81dc6490cf940e6020802900de40de75e8376a06b062432f847ea06702cc05a8022a06301dc03a80229f9b1b3c7e6502f82e2192418c4815840a2052816c617059540ae3048139057940a624681a4a04f04c4300843e8aaf05c419885569f1f0cc47c745578aae3eb2812c13d004609dc1634a4794c20fac523502387d624da810c2e1025e180c15e501f828a111a80ec4871131406e0f5815aa03318043135017860605b280ac1e9066a1af4172835aa0270d2c0be81daa02305f41924fc1896a0e041e84f9f896a3e7c7e08022a01f167406183e6a01b3cd42ee500b87e229727f5c7610ee53d9e0f88f6688d71934235455994ba22041f68a468aaf3fac0d2411b8aae13bc2ac410d821a046c011500980820892803c0fd03be068a38bc7610e2d40167f581a2a007085c13382caa00312d47e04ffd82723ff27ffc0eb04f93ff626183430c1209a415d875d8eba1a527fdc37106de11f27fcc4b503923dca7fbc3b5030e12027fac3ad1fe13fce0c181da9fe31a5c34d8fef89023fb60e58e6e9fd71c943b34f8f82e219247c781a49fd31c643944fe786861d7c37883190252099c1634fe5839612027f1c09d1fc31c143c34fdf8dda1d027eec6e30efd3f6e35e8f959f2a0d7a7ecc65d06493f5e0188ebb00453f5675d80789db73b6c26a4fd38e321dd41af4f758ca63dd27b7c2050dba3dba7e8c4ab1e01126e0bf849b03613f3e1018f5d8d9e3d727e6c4ad09b13dfe0fc86d91efd3ece0f98fb29f9707e42578fa89f930d740d287250eed3f1e25983d089631b3c2584fc58a1e1552374c12d025609c43a686e89f5705c47d5417982f205ec0114fab86623eaa7e1c12f02b53f060bc8111035d3efe34c86a10d093ef62bb8fbb8e0a1fca7dcc1b31d8e1a1a7dbc45500fd3ed630886b29f67045c0d545cf8b9e1aca7d8c58d04a13ebe72a83e88933194c24c86849f030cdc7c0458b8662162a7d6c1711f57192418d4fa98db213627d3c35d0cfa20143b94fa59e9e0eb406080bd08fa103c0114fa38fbe1ee42204fa182fe3dd27cfc12103593e7637187ea9f371b3c2568f5e9f3307440b64f9786b63e567ab815a9f2704f41644e718c1204e4220458b8c9205c41a1848d0d76079425f87d10fa61d7c390880506360c640d181a50cfa19ec73880870ac216f406f85730fd239a43a487db048a09c4303858b0fb93e4609f82c69f1f19f4393c727104111ae0bb846a9f1b04fc1644f8b80a608c27c4c5970b653e1e29682309f0b05ac03f4f838262056a7c0c6bd06b912c60fc84b109b13dfe25584d89efb05fc2404f7b8a6e0e727bcc1cb01ad3dde0b9848b0c8e11aa7bac3ad09013dce0f9811703593d662578f589ee3080c7b7c4a709b13db61d681890cbe12027b5c71d0f8d3da60f186c706b93d9e364835c9ecb00cc10a4f638a1615523fec7790ff93d8636f877c9ebf080c26c4f5d895213627adc0331d7d3d660fc84d89eaf1c6c3bb4f559d7601ea7a9c4ab03593d4612f807e9e5316341294f0b8a5a3c52782c7b10f053bde083800d01413b8e26a867d1db720143e94ed78f0a1cba768c0371d7f143c10a4ebb809e01440ed4ead8dda1cba752c1bd0fc13a5e2848f389d1b16542d94e858d76123426a4e7581e2174c1414e718cf6141433e4e67897e39d2726c3631d09322e1a68f0a91770834768482d86c63afa415c02b1ce120a62828e8c904f141474b457985c215e2412c4c91e51208e0148ef6903b0234733481b868e3c1240bcc8b117520562638eda901f0d0476b480986c63aea3fdc02f1dc51f962608eac8fb30d943f247cf805e3a920dac6cb036909b6106826c86bf0d041af4251868e0942121c20b0485091e1058246848b082c122438986ca0e221c7c365071d0af61a282bc844b082411242238412088a129c34704a50ea61b383a885730d1415c4273841a09ca137c20d04dd1f161a08e4c86b70d041ad435986820d621abc34106ad1dee0178376880f0da4203438b86ca0e2a1c6c3650719100e1b48402880b0da4202446b898211aa396c77b0e591de63bd87788ed31dec3b4475d8ef61d723a3c77b0e8d1c763bd871c837b1f640de47258fb21c923cec7d90f391dbe3ec87c48e0f1f64383471b8fb21c6a00ac76f00291db63b7876c8e0b1dbc38246f98ede1be23a8c76f0ea11bb63e786ec8f9b1f3c3e647a78f9e1e9a381c7cf0e051ece3e787b28e8b1fec3a247398ff61ce23a9c80f0ea51ee640787b8900b207440d47c1903a1f023b0c81d0ec11f7641287dc8de3209437847bf904a1efa3dbc8250f6d1d7e412875e8eab20943aa47f78fee20123e5c7f70f951dae3fb876a8f9320243e447a390121e8a3cac8090f291bfe40486fe8b1f205c2c747a1902e1e823edc8150fb51b7e40a86de8f5720543d54695905a1a523fac8270d291f8641586948fbf20a434a47dd90461a522c7c7f50b1d13b63ee84ec8fb71f6c27647318fc213b2397c7df09d906f639781bc8e5b1cc40de47298e5a) (ReplayFast.packedGroup 6 0x311c634802f1cf6038488140ff81fe1abc34e84c70b6623bc47283eb11cd23be26688de81ff225421180fe815f02ac05786de81ff131c44a84b311e612d444c81e5099223bc8888b3918c64404634850511ea186c2108413221e305462380ff1daa0ffc80648f5898e23cc44a8485220223d430086c109aa443c3ea8299101a18aa888c4251129443e2108413182a311c017850901c216ec884489598aa441c26384c9112a071c0e781b0a21b132c26490f8a2171a9434e85fd0d0544260828f319e621792883c6a50d3a1a12476c67717e1225644a910711da123447751078912122c4795105824606ba7d8c0b11f6129d626584c914de121c53a51039dc20402880d1010d5e1a742d946f58dfe1bd2880d1010996293a880d101099613341f58a3ea203131c2658a4c86b31b1c1ac50ff8996132406c80e101be2bf457385d3082143f60758ef0a18f16f406f837d0efa1e1c3c187490e26431a87dcafd15ce43e61b88ec0a1ef097c1874af995f23cb456f465f80aa0e620c4c65f03120c9245fc337066222fa7d3c6bd0c8e3e9a851c5072145408e2e1864904e53dee02e8f7aa03b408c4984895912a407444b4e9d8d9a3a72767cecf04e543d67ee85449ef306fc7bc50f38daa3d7a878c63f0aa9425e04490969cbf09cc72f9054a1df17042e28318a1db14ac1cd50eb820e1c3c38050e987da1242067c8270ce6067428285bb01c21fa43f887ef0f561c4438187cd0fee101c73b81011056124c2ee8299019e134440850e78d4611ea3d9c7b30e9d439635485b2a1c7101c005838e810b02140de50e1819a028a86fc5ab0ae54376044855f0751436e28d80430719436614d909d0336201c3888e76a0db102483687d8a1af0afc11950d58caa1a02869c51d2011434615f8280a19f1ed4866c7130209432e35086990bf717ec340501f8c32407a864c185063d431e3fb90c584e61f3c861c3310bc943067c086f10ee13f260f18fc8a17f19b4315880d0ec542f607485c5081142ee0068272a1731de44094a05940a281c2448922a16f1fdc3f7473184e61d4439850b58d86189c409877906bd42b6361835e808b08240458045002942ae0b2807ea09f1b7c3844afba14e1fc42bb4ad9a09e42ac58290af215a2d245798ad9050e2bec576909d214e201a859c14f06f542a61a5834d215142c614f904ea15f0d2c1a682a51ffd42b6855850915e542ae1a5834d161642a62e682a704fd429e3c28e7aa14b1584851c37d1d0615ca850c4f309ee155284fc34d069205ac31f830ca13b16ec73e509b8c46178a7b5cf6b02b5424e7409092a1331584413509788be0eaa84ac19d20bd424e1d58e6b8142122c735509180da423e37b8544a11b0f541d4508b8ac22e12844c51b0a89419683287f09f3b13fc28d85ab0a8a3e742b950658e0641da3c5c78b0751412e82e87410e06417a13ed0650d621a7c2d9827d20960d3c1a48eb304c9421e0cd905ea10b0c4c5bb4ebd9d7a0df2841c02906fa3af4036478f8dd61e3a840c23b00521e1c3bf86f90dc601bc1708efa8e771cec1be507f8eae1ca283ec69f0d5a17dc3205059a0b2253283dc04300dd026637d8098a0af0d341a49056a0f3010c0a7806ea0ef021c04e50758efa0df2839c5610fb54196832827ca0e3159c1d4506f81c216ec203506d8f621e3a835c4c5016206f2834c42109b1419e35381cd082a108423f5065869a0d3c78450638a360e22772c05507392d9e046856707552d8e1b2851b0fb52d460cd8106969b059c1864b4986960d34078c0f10ba60a125a2c03507052c4674085708e8f1d1c34a49158b7a037c48a82710e9e1d2438887ff15bb3b94082491585ba0b7c488c1051e62178a13ed06316222b7413e86a706961a7c0e281cd16c62d440d58b45033624544888b4d055a0a7c5b38681169219d41898922922b2d445b1827d0d4e0d2c34f8349122e0c4c5a482a716ce1a0433a892c92232d4413e86a706961a7c48882d711f20c4c1958b4920ca2402488cb5104fa1a9c1a5869f069a2444189832b16922454832c2a70d01418e13e86a706961a7c1a68349055e0aac1528b67169a2d245a88b630d022d1433a8313139625a416b89f2934b0ca44d2505f810e028282ec31320ab158477c49099212241c195890e96c3146c5aac043071d2a9e28d8efa933b1714074840684fb2a9c1a5834d209e2d2413e9055133a2d441898b4484fb413c5a48eeb16aa4174553834d06922d9c5b08b1104fa00bc82f899f0b7a09c43a787490e221ffc08285e302920bcc1838b4ca0bf413c1498b4896c32d9c1a5834d06923ffc01b8b6116920854146850f169a415e82b8308a0bb3bac5aa850716c5416e2de85e284fb0d2c1a680d901be09f45a44f419e82110282cd05905ae0b74456505991360b644a74aa7a0b641640e981c50692417c7638511162208540198aa70c6e41745a6505fa0b60d341a4905f20c3115c183505fa0b22d84588905b03a61a7c0e286ad06922d34320850f042a00cc553905d82da053c44d82d71159416e82c834d069226e41848b4d05b60b7c4a74b6196ce0d341a48037042a143c5b0905713720c243118b4ca0af1a7c1a686ad0692415c3205059a09e2d241a6834920aa2d9c149828d16222d3482bc167060d41568278b49069a0d247638b1105162d34829c6370611))) (q (q (ReplayFast.packedGroup 6 0x1f6c2b183a30fc21eec21c843b087e012c1c64439898e132c2668a870912250a200c4cb099a147428d8b131e5a2caa1e7c5bd0bba19dc59142a19272122452e4155882a2cc422f81d9038e13241508b2b0b962a9406b81548543132426683d514810046214801082ab033443d401195922c0c067841900220d8c281802d02aa0a8461a8c3f0b760df43be83cf0fb6082c5bf43cf8996133428e851b16b63cb461142a1805a033c2818363083202241e782a110461df43c387811cda1c1474083ab153a312a1e7c02d212e1e441be42a1819e140c20c8ac70b960df4613877d1cda42320aac41902aa30d42af8c4a83331c540ad4155879e05541508ac2819700b40cc80cb01350a860ec81c7019a0f2406b887682ab2c0c1e78c3f15322b24008802d019e140c1be87830fee1df43d5878909d613a42708363097a0a8432584630b96308c0aa85850cde100421b8439015e0f2438e84870bba18843f084d303791c762638a368ddf1c7434a466f89d2138487141558b96308c0b280611532131c25e84cd07120e3421c8047079229a446f84d31fd20552150c02d0a060df43c187cb0fee1e1c382877d0f56132426690bd08122e8c00680d905420f2453342a182ca00c426384c90cde188c5e282a10792049c53b818d07da026a337c5e3050e049c0c690e901350f3e564845f09920f3c51a4011819e131c2658c071842004430d8623182a2f02333c4cb099a147428d813596ae3cb460140119842106460680cf0a02117c2dd8367152612f45f884030812004409a8c39212e1e5c37787f70e5e177428b85190a36199c3378fa29873157c60d4bf18f561ffc2ee867717b52f26029807c975b132c2668b691e5a30ca564cb03019e31745d68429182214041be877f0dc62b2430d83c9170e131c266854314620fac51b4ac99606033c62e8bad08523044280837d0efe1b8c26384cb1592188c5e44ac9819e2e1c28084c70996151c5f88ac904762f265e48c1582ce116a5f8c4c70996059422d4bad805a10a46084b878996133428e851b16be3cb46144b0388562ccc5968b0316792ce622f90bc9607022406784ff0abe2c0c598841f165200b41be877d0f0e1e04736870521252c0e2af8367212e39b43be8379084e2ca2154c5cd01d60aa41414a9d811239aa3cac1a10141033e06784230f2a3054581802d06ee2eb462a8b390f0e1c1454e8b86975b10ac0674acd8f0e1c140504a9d96061e5460a802d2129243e82f8fe11da91f1e40687de8f8729341f58a4e8f2b109c06746e5809a14941c640ff8b763cc473b40cf81fe305463486e5160610a459c8415188e108462a806100562e1c6318561019d1b9607f8c15159a108462a8b0303b2071c0e78429167206b40ce80d7019a213a249c6e50f2a437207fc0ff005a2c0a07fcc690a120df43c187f70f8616ec3e380ff0926178a479c1eb0d821354646862a91db052447947c78f8e03fe30d80ff0292131c265845a8f8f2ce463487c30b7614241be87830fee17744768c388f872fc4634850906fa1e0c3fb877d0e921e1c07f8a9d099612f42648c4706e23b045d6890f0ed316f4389850906c60a4c3e780df0bca178c0ef8173204609cc138848b08d20cc409787c30f8e1d5c3b4872d204201147d64bf198d214241be87830fee1e1c389877d0e920d8c07f8a9d099613245f88c4706e23b045d6820d0b7a104c62a841916720a4c3e780df0bc6077c0c88271201a12342f2500d898e132c25e84c9099a2a2c5448139204e02bc7ffc7b90e512fc6634850906fa1df43d585bb0812038459c8bf11873109462a4bf197e231a2615c2f510212fc6284837d0b7603fc3c188ed0fee14240a484c709961774479c61b08b522562af87af0f621e543c183ab00063b52375c0551d95172e26584cd0cbd03fe07f8b0284d71bac3c140ff8b9603fc20b8c4681ff108c2158c5504d630e422f80ff039e3dcc2648b39033a24ca2e5c8f318aa109459c8c69112a00ac1358c3901120284380870f0b9523ce634826b1872022461588f31672067405087010e1e2fc2479cc2b04d630e463480890852305428488f306f930ae015802d201a2ce25f8c02b033a172e084849385362fc2135c493188e172c135890f88322ce22e5c4cb099213341de83bb004213e4208426b98c62c0c0158b87010e132c264836f0926311c7608bad01be09ac60a83c518aa067405087010e1e0402135cb030056132c264836f0926311c7608bad01be13341b1826b0786008420885cb18d20de41498387a19a1e1a135c50706c62e1c2b08b030056021c26584c906de124c6238ec1175a037c105910109ea13e4208801f06f21b84765877d0f0e30ac36f8713070e041413587da89272c0c07f84931672318c8818c55221e2e1c352869d098e071c0e784c9023a045c5f883250cf20684502890f06260c9c5d6892d1ffe0bf4757510fa20e440e2498425167140362148c1491eb173414148f38f0e1c1405081a117e1124e2498c6291cf1c3c3c18376892700ac07080f5112a239c60a842702021c343e4842118d21abc34e81c7039e133462a81ad0ce6124c477c5b32039239e01580e106d2440c1bc489583362fc207fc895084a2ce42118c690826311c0708421182a00bc73d87870e26041407f88e706722fc2473c4250842104c2118b39182a) (ReplayFast.packedGroup 6 0x271e055853b05321bba4a1c53b169e1454546851b0a3a250c2138bac928702ac28d829b17b902ae28d851d0a2a14ec4a180ab0cce2a345ac8b2d14ce271c5a7c42905512cb60b580351791271e01389c69623038420381050812178c2f281310c42191c7d149c78a3614740558667082a2a7428e851b0156199c28a8a8d17ba271c5d684db158610845c34ac3833e19dc07f49c78156109c33342b9855a3baa055cac3005e146c28e8943059a2a4428c84db09c613942738515099612f426682b9175a0df43be87870f561c4c5888f2d1d96172c01d8a67165a2d2c88682a3153a0384204840706f6041c36f8173026211040a689c701563ffa588cac3005e136c4a1851b0a3a0ae45d6837d0efa1d24166851909c614545ac8b111e2a299c5968ba10b9a0a8c140801f04652cb6017837d0efa1eac3a480df06f609c40a582bd0eb6105c3dd8a9d0882101a588c2b3057e2e8406f827095f32d640b5866980662f2215ccac3005e146c28e89430a32145c26d84e30a2a3ce4310853f05722d6476585cb0076299c84180cd0fc10ae6017837d0f061fdc2f28f39059a2a4426584bd099a3cb433487df0eae2a5c5d082b9053e0afc4a64a97805e0df43be874901be09c4810837a8cd313342658f2d0cd22f72548c4cb099a2a5c7968a90958714ec3774ac196b2014c86b4aa997ba3cb45a94a9996221e02502cba11e5a2d2a4a1c51d0a36237c54c910d1286299c5028027153a03845544a9d899613345ae8f2d184d2816502853b0f21281628e851b11be1a74355853b175a190431189b9153a0aa408e8a04953b1a74355853b0c82250c26384cb01ea3c6422d49438d3a131c26586ab0a762b0c4a18a99158210042138667221a146c2e58a9d184d271e26384cd138e108c2448b86953b2a74070851d0a36108c5c38af9020e2c0e0ce87e095f3136c7a34ac39532443428d85cb184e2b042008a9d01c2147446f84db0292041438787110f06201c5618bad084e0df43334ac98a220a9c7b24ac389b6138c84d4ac182ca281254ec51d0a3614ec377802b0fc12a6628e851b0a2a075435582c71532100454e8b591586009c78a8ac09587147428d8a9d16b2075435582c70a2a3c5454c84010a36147446f8a9d1742037c5338aa9829e146c28e84db09c642cc08286670e22109c403909b17592a7628a8a8c953314ec549c0f50ddd2a3626584cd072d299e26584cd15823cb45544a05885614ec34e84c709961aac4a1c64108b5237e26584cd17863cb45a747e18996133457c479188560aa2377c6ef00221cbe2128ada8e3b082c27f90728ddf1a9434e868500221bbc57f8b090cf22bc2377c2a9002200dc35284c7038e073c2648aff064a2b8c0d88af1140a0c4c573864b81d60a9414184f30429177617285b582ae15967ab835a85532b6c008c0cf055213fc0088401162e082c2b085650826108c2108b3116862ca41b486ee8acb004458b82a9019e2ccc2b0840109fe15945a18427165200b47268679164515962b0820b09d619cc594841516620da43254011855200442128429019e13fc2b285b517062dec1b1841917020de43c187f70e3a16ec2ee471d9d8e2e4238acb7d1e5a2d1a2eec6730bb919be7ee837c8b6b10a406784190cde16d42158c208b6b033c21484190cde1c7427f87150b6a10ac62785c50dc22edc18880eb054a0a0a38ec0cf0a3a146c2158bac8e2b0d8c2b0820b0dcd19be2b0820b09fe19bc1b184eb170e310c377c5bb0dcf3b5c1bc466f8ac2082c27f8c0d0cce19bc60845658852033c27f8419085615945bd8c0d0cce3044610820b0ac219be1b486730c9716ec747456589fe00b41be87870f021c14740856517062e443118b710556059c26484cd104e156c1e18083004202840c68ef08acb158401684ff079d13ae1b190991d060de2218c5611f390aa60678b3d0552140c280843118350aa60678011167a10646258b8b0872132426684eb0776156c2b28c1b005a41d410582a88acb10bc2b244eb80222cf4275802d0c9513ae0678011167a13ac1be864b98360f142b2cc5917161a9434e84c7038e073c2648ec71dd631b433f82a5064a2fe40d88bb3062619dc50244eb967a106462587830fee13ac2898ec71dd63b246368287179e16ec84d4431886231b22b1c5bb0bc513ae59e842507a1119614382148873132c266851d0a36012a093c021024d0aa61b48e690fb63be42e285bb06222ecc1548c6c879f1b9c1be43ab87aa1b921d1c32d2185088e1898e5e82ab14740208239044504ce281837c809730bc7968b6480230044212804a819707c4364835f1d563caa025c011019e2cb402584211652140c016837d0efa39b41ea90dd1679012e00880cf099a132c5958f2d1626172c55284211652012c2118b42809714040208239004a0df43c386f9019a01b2008c0cf0996071c0e784bd099a2c0c0088b33165a2a340d68b4306ce02242808155165200b41be877d0f0e1dfc7318e6d0df21c14371840100960eac27585630aca0e8c5958f2d0b962c4c5528041019608e436f8efb00de0894099861d0c461884377815687472d0c5998b290a0200b41be877d1cda02240e381cf035a012c1ea83a680971004280802d06fa1e0c3fb877d0f120d9c54684cb097a132422f846516620dc47608b1b041a16f41e7861d0c42)) (q (ReplayFast.packedGroup 6 0x3842e2828b06f60b7413842238a76088c21582a9005e012c281837d0f0e1c14389877d02ea026c1b2819105431d2403282a117362fe45ba85c50e390a86070802f054217141478273020e0c4c0cd8ae2854300bc573908716d9088e0ba85030d4a073c29d8aeb002200ac070837d0f0e1c4c2888bbb0336041c143828f042a2e5400d85cd064a0a0a0bac503082e026c29d8afd002200ac1be877d1cd2088c5e38417055a05d45d28c4b17ca41745c042238a760044015804b0a060df43c386f90e260a8411d8222854300ac83c8223958e4144564828717ca2e940cd8ea2832f1444156821483230a8c0bac6a5039e173415f832504fd026e29d809b00222b7a04dc17516ba06445ab853b0136140c1be877d032e2d7c2118b690b76012c1b28065168e1c745b24197832214ec5ab809b0a060df43c3870515be067482f8b46832310845af80f5038e073c29d8adf035a0674357869d098e1334477893482eb14ec20a8b570a06026c20a8b57099613241b88ec1169605d4263841716d20a4c2de837b11da3ce20bac4cb0992038406f8b5d21f22d2a04dc02f0ddd020e564905117b62e7c14385c516f62bdc1118c1a8097020c27f804a810705d4533853b0dde009c26584cd0106026c5d68421082a2a740c88f2d16be04d4208419198522f7409ac29b1585026e213808381062a7420b8083153a133426584e51e5a04d41b1817514ce208c3c187f70f0e1df429d86ef004e06442098b5e810704d40ba8a670a761bbc20082a108c6020c0cb8bac8107108c09a836302ea299c411877d00ca0a84231820d0b8a1f6c2ad84cd0996139479687870e0a1c4c3d587490a761bbc200802709922d7c26d8b39029e052c5ad8439078603f404187e1019a026a150c13506c605d453388230efe1b8c1508511054e17342118467220e17fa150c4e506da04d41b1817514ce208c3bf87a10f061fdc3c387130efa1eac29d86ef0802009c54884bd175a06441508407081214640a6814b09ce3ce473b86210c3a05cc58884410f7a1edc39687d10b4e032426a83fa89cf14ec27386ee8a3304d429d86ef080214f2272c13506c605d453388230f061fdc3c3877d0a761bbc200802709ca2eb40c88c2908262a742dd819708c6146429ec4e706f514665ac817514ce14ec37780270292053c46f829f057e0c2c30d8f3909cf0a6c208419786c6208c3be87ab0e920a4c859837b029610e20c8cbad0e261d2409a8363080203d454884cb097a1324242843306e20ff476082a108c6083414987cf1e720dec2f282710322065c3b4848d201913965ac813506c605d453388230efe1b8c3c387130efa14ec377802700ca144420b8a9d0846119c61484db029e237c1568215003213940a4830b057e118a272c7ab0992133410685c516721f6c611855b0785136e2008b030201119e0ba8a6700ca186c31b8efb0476237a025c4cb099a012a09ac4cb099a04d221cc5c504e2101c81586091e81100607080df08022a742e984628823132c2668aa882eb172c5ee85cb02ea14ec3f080110056066c5648463185e412c5be44018996132406c80e108222a720bac5cb02e90a8626584c90b7616f454e8ec108c505d65ac8053175a05d4277853b0dde00cc7b282870542237c14f84630b7a037c2008bdd180600bc21c8709020a052403e44398e9209cc1898b7c88032cb45ac42a1850e14ec37780f5175a140416686230562443454e83690b76178c3ff806516fa1c7461741758d3a1aac29d86eb16b2014c1508463221a05d454e88df0dde00cc78a8f8b04922b245d686410532188c2dd89b904ee09e420085010bc6300c3ff836b0a2639a401184fb0106156c1228b7c880316ec0708503005e178c403807d0e223a1a150c6eb16b2014c0ea86ab04ce0a84163823285431bac57c40ab855a4142032c53b0a2a147428d806514ce1bac05586ee82eb1bac56040ab8a3a146c0328a6701560a1c28a8f6520a213cc5d682990526237c2318b5901f30afc140801f21ad019629d86ef0a3614741508bad1286199c01480ab1522146426d84e309c212f4149837d0efa1e1c3c087ab0e261be47408463221a2a7403280e1080e04042048173138e14f42b9843880cb147428d82a1175a02ac1498463221a2a744a186670052136c1be877d0f56138c07c8409029a146c28e89430cce0a845d680ab053603e42008a91029612f428c84e30052136c1be877d0f560a4c231910d153a101c22087bd0e5a1ee43bf86e30a2e1394273817508ce1b7c3ef80650c4210e42d4854888c7132c2668a04880300a426d837d0efa1394273803d0dbe022c5ba42a18a3614744a1866700522a4428c84db09c6139427384cb097a133421584010846105c1be8b87153a1df407087ab080e102423182a1029a052c22087bd0e5a00f436f808b0e290a86150851d0a36105c54e8423170e138c3c8842b080203844a186670052136c1be877d0f56102423184070f0e1be438986371522146426384bd020212244e3853f11e10a8628e851b082e2a742118b8709c61e44215840101c2250c333802909b60df43be87ab0812118c20387870df21c4c31b8a910a32131c25e8149020206344e3853f0541271e039806f03c200fc01e8fff08811e4628d851d0a76237c4e38bad0f22146c28e88df0156145414a8a8d17b9) (ReplayFast.packedGroup 6 0x3c562fe8f14912f225c7ce508d83c62da2843c11d1e353a1e743845a9f4307a417990749f3b3e847ce50238d86408c1af507982e612241b847f9942a1fe450b50758d8e0d7a835c3eb1461283e4ed89dd07d6275a3fcc3eb141d16b63fc85aca0af1b1c2d64a078be619024a2c1c103a2035a21dc6010875225e7d081e903c6225a48ec94506560cdc48e4945940e0ca44a24a478c8e05cc2458468945713cc1414a0b94560a124a4ca4714b924864a4832b066e24824a4c9490652282a827c1c903a2024c09d502f893e19fa815c4ad07a140a61f68a0ea04742e43144b5ba1722d6a112c04d044930e60988c392031407e09181b2a02f048c778481990323eaa496c32d065e24b2393c3390e4d212e1958337109517b62ed86b703da0b9c40790b92031057635185ed02ba3c8a7a0c2751e820c8a5b4c60305b62da2347c68f14c54036351869b0d01401619789189fff06c421281aa91a3234446b4e9d865a27aa623c48d1d3928ae35886af01da311a4f7c92913de0cc45154ff39fe6250448dc32b12353fce63183291401280e1948a029fd30cac48c4fdd8a5e0e7a7d6c6a30d361a0421186848c5b18b48134b698d862da27d1ca1714c20bcc46c4fa183e207940f58890945b14bc1cb49f1851e3712495ca2d12560cc44f84dbd9bfa35341498dbc93b304c409789d88bdb17b478e4923864e0ccc19a89229f3b23240ef89288b6b04c42da4f978d861b1c5304eef9dde3ba27c0c569077d17362e68ee8907f20fc42e4f7582722a427b9c2751e1e3d060e482c69033206481d47278c8e122c0b98726937f121c4df4a91891205cc733475d891a1d7454847bb8f761dda468c3eb11a12d76097860316b93ce62fe86809dff149c2a9468b85f21a2a60ac2e71829167e27b84f90b3d06ee07e833303be0d6c3ba87770e321c940dd472783461c9c77f4f2d85ca26e2502c1711409050e16382c5028608c2795c6bb01fa123476d4f15896619fa347c6b703ca1a3a77dc40d075a11ea77cc17d04ea0c8a778c4b503651a3e19c868e9db7077c26a87d50fa61c6439081bb8376055a347c48d0bb61a3c26a4ed791e20cc40b890049d97149c2a744e58b361392760c2e50b6b07a407e83330b693af613c82c69d630b6c04f468b84f23e42316c7b7101618aa314c62d0d1618a2755c6010c5521360f2884c8d1f1f543e9880d100a189c3478efe9d4712d41e84e9d9db640ea735ce6b08b53a1e20a84469cd7102c80f4e4d84ea39fa708c145059520fe267883e8ebb3ac426a4609868a18243ae902a98d306fc23f4c63891a0cdc37b42bb825e0aea220c6010881028e02180a32111315630182e10c5515960f480fd066615940ac4c4781de076a61cc63902b5309e33c86751c21308e205845a982b0ccc37b440781c2101a3e0c14505911dce3e087728bf712d47b941b78c7e046a0aec6a30d3617ea0acc15d036e05620ddc1bb0345301e77d8fdd06e92fc64678a0d05e628ea5e1c45b0826111a5d6ca1713ba0b6446c4b958d862e525d1c48507a12e560f48f96970f01442234b7f92a2228407e88fc96fb017411847558d8607a43aa4b6986b62d9685c862a96bb1c643ab880d0576055c149862696b71adc2ed862696b3006400e807c96a7180c0978ea48f8b014c02882ca840f081c0ed4755a0421d541ad46f79e563aac3e240a38dee01b204fc6030c55000e0518003013d2d4602a90ec969f1f1c31547f9901a1fe25a5d04f020d2d1e0fa81aa967300bc2de8e96962301541cd4b038b7a037c1394af9a1ea0df2575c0df0445245614c891495c7141c7264adf8a02426a31bc1ed0c6d1e56043879495870a6c84e4ac18a0a4362554c02521c12a7627f90de9523079481448bb852622ea29ec1e50a790aa624482a8951b0d2c74e4a67805a0df2502c34720d5271e0fe901693071b042bc45d38556174a4a1c23921a523c6198902e91df078c7c0449b83f2126a475c4a31ee912962528fa086f30d8c1bc47c58d921f1246fc503101120fe4c183ed1309208e04385610489206e1d880bd07c51f8629385290d651f7e2868b448f9312843e442bb8c060aea3e4c40b0f5d1ef6529887b07da29023d7c17f08fd1e460e481c103591c562b483c28dd701640ed466787e228e231bc3571d6a206a2ffc1f5016a076a2e9cec71d92143c82b45a98b9e0a0a2adc4cd0172076a2a4c1e902ad14fe1b685370c9d14f624484d48a33078c0f681e9107d139e3e487ae89cb166427d44db892e0eb47fa846789b206fc0e184810d4639ba231c09108e60f0221cc69b0d4619fa215c1fb104a40c42648ff2882307d4761440183ee3aba154c17305510dc60f281a2855307940d242a18d824062111c5bd04e1064626384c914a624cc2468a5882eb121c475409b81c2037c5d24083884e14ec04181750dde2bdc07a81c7039e2f6c0d5819b11f9020e0ba841701361a940e381cf0a761bbc7638427181a03840418abf04762f04156819103562bdc5cf832317b6066c1478b7b0626241a0bac17504460aa415042bf9dc2041a154c23b0a0614ec377802f01c20df43be87870e921c4c154837120a22b241438b9b16a22b9a150c22302ea012c28183650a761bbc01780e1057e0df43be87870e261c141b88ac905410dc655d8aa1052a2d4215fc0290096140c75e90788553)))) (q (q (ReplayFast.packedGroup 6 0xe9c20285ab098a12fc237878d180111be1d385ab0712131425f841516f211ba202c50115a90e9e1c483a70a0230641ba877d0f121eac2028403185a31242218c310826314a1d3cadf0712130425f8b07091e0e9c61d83c518ae10a420a8b3b189206742738402891f0e243cb87b1091d2de63c487ab080a100c6124adf897e2ff42248a3688a300cc02a851508a12af60b58a9e8f9b0a6456f445188a23b923c9c7a10f251e8e36985b28f1b10143c687a307e51e9602a807c891f100c20a8c4888df1e7c1f943dd806a445a1d2c513091e11bc57a83dd07491146226807c87eb00cc88b43dd894e130425f849d14a50e96287848f183212fc262845107ea1e7c73683a5180a1ea4382878908de304c2d5840518020f7426bcabd1da62de21eeca3714720f7426b85b288a3123c0668abd018a130c25f8a33146e114403f446f891e0e246078bb51826306457a83d108de306433984c5097e13742d087cd0f4a0fd23e6c4bf018a033455e811b146e116403f446f8fe21f342374bb5891e2d061c48c0f18321f2e26284bf0b560fcc3d2c7a50f9611ba247c38909fa2d045da83750efa123c62d4ad595aa313262dc77d0efe1e243d08405189a312461684431862314e5fe83c7075a307a626c4c5097e16ac1f94c318982130c5254c1f898a130c51f4bfd898628ca5dac38909fa2ed420187b10f060dd25dac3891682131425f8bb51cf61dfc3d083f30b56104c6244bb589fa131425f83750efe1e841f985ab1892106459d43a7898a13041d34b41871213f45a0850f06ea1df43c187ab0f96100c2378c450826314a5a0c50f18c12c361be8f0508052b562e48374953f00cc03e449195862f62201c5bb0982130c201446f898212fc237448f8b76130426187ab080511be339848e87130e2460f8ad5161a2d021d2c4c50982157c1d24405898a130c8314389871210142878c66880b12fc2628ad5168200bc1c484fd06fa1dfc3d083f30b5631aa1c4cad5168200bc26084bf0712316c1bb87830f9612440cf8bfc87132b545a08405189a2a7c26284c1098612fc5da877d0efe1e243d083f30b4231ac2d58c6708de0e246188443149a125c5254389898a130c1c485150aa511be26084bd098612fc51a8a37146611bc26b844f22510e9e04483a6976b2b545a0802f2285101601783771e0a1012586c4c1097e10542108b0d18b631340ce840509cf139c24844058982130c0708404971f1b647464ad5a2822c348a28ad5005a131425f8c6b1daa1df43bf8e690f420fcc2d58c671eb60a945fe8b8f20ba2ed28a2c02d098a12fc06683f50f421dfc8a1ced518d545062148c1e84e317141385081804a01b2804c51d00821df48408e63201115c633a85050ae144fe7b284ef1f1544f6019805300f544ee43b8a3707da28c2615c34d0c1e1aca1cdc1e700ce30aa02ec05d073544e62a6854b09f544de36c859509b2070c1f35135833a03fa29bc8af00ce218a1cdc537073544ce27a84f10aa944c647e8067112508ce2968232a0db233c7abc87700ce25ca794c3fb0b931e8c3c045c78b92171c3594efb8cae3bea2e0c0b11e51118636481f106be1dd440686010c5604c47ab82f30c021b240f884bf06820fac2d380cb06be1dd43b887190f721f742a48441204e170423080e1008641b27abc2f31ead182e306860b09f544be1808f8ca25b07441f34f57a0363d5c7544441826211021f4c3b907d13ff61798ea880e713747dd800280e30b3c7fe400180e60004038512b85ca1592894c7e10a9d44868229120a24f26dc431912587de26ba2f6c5ed1301016602c8398a24704540d9512194360c9c4fe4747898a0d1c2c6874704a5447e09f816ca23b44641f045ed8bda254288dc07b009e01541f345ed92ee25fc42d85ed12d544661ce80591cdd445e02a807aa0470bc48114b6596ca0d7a88ac56b0775444e25b86868617186c185511183fa0d8287ec5fd0d0d430e2a6854b0c9d042609f830e8107020c0674103821200140814ffb8a56154a47cc32b11f1258647d8971066225824f7c32b128d247648e89ee9f4b297c50a833712692b0e2828ac2958300ac56045cd854e173275ec2a521f92e1e3098ebc85770b8415d468b8c261a2a3e0c6190f812df629b8b7c8e63083439846e9825e1ba225cc4b91f7127967fd8fa4939f01545c34987930e27944e78a2693cb0b5c17889e4939f0b7c4e749dfa186277c16f82f11399277e4ef82d71431443e4a482f10ff1440e2a0910194b629542448936a1eb1b0426a50ed9d060dd2874c01b003e01f2871c24121c31cdc3ba4b1182b63d5c1ab43dd8a5e0f7458850df80a6426279bc509005e3cdc2f350d984063b0a79cc6a30d363ce2869ca0d019628da298c531045d1ff63fe9074a19b066c82550c392d625fc16d8958a17325ac4bf82f31141149e29390b38a1e154a63ecd2f12f531c663e823718e1256e451896d05b2256a4c3c98712da0b6c4ad509d9da63bcc411443d826210f26c3cd87047237e282bc97512f60fac4be47fd8ffa415a05bc0b701ad234646888d8a0d741ac51c5071811a41c2756c04d1d59426e31f8550a13314c411842558a620952654c5bb0b7a32a284bc7f7212b16ec2f250238a82408a849ca0d05de233a6cbc0430082365a7dec02f1d2d0dee283837a9f3b15840438fbd0139) (q (ReplayFast.packedGroup 6 0x794360853d0faa1f443e9880d0ebe1c8475381a305160a4c80c4af383e6404a4d2c3371205248e481892313492b7e19888188b9317241fb4ad598c623f255ec275061d282629986191dc9255e1f5897488eb11d421942d385ca0b4c4ab42e1825e0b8480d49ef85da253a495c4890ded247e49589ef123e0cdc50449ef865227ba040c4a3010127ce19c89f2953b1b4486a4a9b89d209ca54ac03300f12a3e0168a898a06147457c4a87862642ec12342bf81be0afa539c5951fb929be16f899e943f3d1c08149c98c3238424c5c1fd223d26262878ec89297007400c807a922f183c89742bb825e41fc15d491182e20cc40d249098b2a0e4c1f346118dae1842483c2d91f85240e4848923125a245a474c3130dc108863a482090b7a037c3ed86df0442088a232c50f08c923862658fb4912b173c14248478b76038448841838306103c23e472d868a04bc39647ed83920c8a3e5c6bd02e6122c7e442798c260b241658279061d1d663608f748e9b195476c473f8a06420a39cc7390eb1170e27a84f90506050a2dfc5bf1e5a23a22dfc2e705e622c21aac15904e307a47e940e981d209c21a9c5070a061424725433f8c1e0b1a137c27705850936286848e849705e40d540e78072144c1c140e38fda2e743e58a9504fa0d2c19f834d0692211c5de82b515e622545eb8c1716ee2724144905d06a60d54126824b0e7e1d34136826f01ce038c2e185bf1d49211e3f68b9d0ba62c9406f8847050e0ab460e85bd0fda2e7444a8c1716ee397c57948478ba62c943f68b9d069607140e6889517ae06ac579828f0336241a3e5c8470f9642c45ce47cb908e2f5c2e98b25069607140e6834f112a1f2c5794847908e1fb45ce8895a10a2f5a3f6cad9182e1fb45eb4847977a0d2c1a6834f069226244c582d712952086015819b01411fb61a5834d01e242a48578c09183a2b0459247e7866227b23e5c1ab0336240a2a2c51d0a891ec631a8f628f1b07a40f688468d2715842bb4445888a1bbc0678c5917d62e0c57f865b833615840158a9d098b3eec82f444598b22bfc2228c11005a3b543c387050d261114608802d1daa1e0474085070f1a2e0a222c7a1185210a4599836515fe2e0c62c802b010e1584222446f8416021c36f44458cb61e84614850508de1f2c5af85250f62111426247cb8a0a144c2968f251dd6154c30d82870b42178c85b85728f63082475647ad850e3baa3d0c4cb099a0e5a3cbc52d0aa51e3606284c7099a31641e88e89110a0fbc5344693a0ee2e0a346c09d1d120314820465b884e3172262c429166512fe7f18808890720243c387050fd9111607080df088911be2de85bb088b2e9c8868c42881316ec20443a583ea06c20dcc3a5037211ba1cbc52b072d100e0c38402882f102c23e43a58372131425f8a4286db24d446b80fd1369081e1d283e683731a3432d84450372081c205836c840f0eb432d82068373120c32d84c3097e130454581b914e20eb420b836c8907196c26184bf0982120c545468d884606e232dc4491862136c5fe465785ee3b72308c3051e0d1246410877906b911ee2958ee488db142c2d944678b360e441f344038306008a1d3c5951dfd0e960e8844687130f841f186a31fc90db623d847d0d463fb20dcc467098212fc5298467098a12fc52183a5037212441c483e106da11b21c4c3a5037212441d38389098212f434d86a30d621654225840b225211ec61b8c450842100c609889518c1124626184bf08ce2932241c49d14e1119e2248467092a130426184a714dd119e2248c31037211bc7f8846688df112460f446d87c239bc22183910396120c228c6570cb613ea1efc5951cdd06e60dc844907be081e25f8a36837312fc26181b907be29c20dcc3a707be081c40a869303721a342618a1f08a61154539845111c10f7e26284c308da0f7c1d68a3e88db0f7c22484bf075a131452143df87be30c2228c2f316c9111625f84c114a50fe605c83e6840f130426184bf040e0fe422284a71515111626284c3097e125c1d68a86880b142458643f9840e130426184bf14e2125453743df898212fc2248a52840f081c2288207098212fc2538a528767015454f420788920f7c1c483a507661244239847106de131425e84bf084a113422584a1088a100c3d687b10f421e0c20285a108da11bc54783f909ae081a237c4910712111420187b10f0639ea236c389088a100c3d88783084a0e9c2368490880b0e9c1d28389080a11b673d8b36880b153c76584d708091116250844b089a10941ef838909221424239847108da0ecc1b783a7074a3114597802f09ae11142a78ecb080b14ac202444586de135c54d84bd088a081e0628595080a081c35944458b42131425f837d0b920fe21efc49d08dd081e36d844507be081a248c38908da108460584030f561ffc2128b270922306226bc5290c2213ea248c4910711123e2958554880b44b45e143b3880a0ecc1db846f898a12fc2248a6888a3130425f844914ed101626284c1097e112454483af14ed0e9e2478389074e101457a848f08de0e241d384050b56131425f83f30f521e9c38287e709ae140402a8451157a150c3118bbe89cf096c5be448f8842139c1d385ab0712131425f848f082a310420187ad0f420fca273c389074e10145a0448f87121f2c1d3446f8712) (ReplayFast.packedGroup 6 0x413447a4a278512289c148828f13ca29a65a18a6d1525289e5348293144d29b64c48bd294d30a245dd8b2313121bba144ca6d1d8e29a41458289164529a61438a690a1e085400d8a6d0d4a073c19288f51d8e2e6c14a8b1a94db0a1c5348a6d05320a5c7688b2294e3005c1184a6d94d20a1c7688b43052a2ffa534c6ef052a0a64513c9e517fd28860388425088927960388423088927061498f3283232f4c4e08b4280e301c42148427032101c65d1807086f72b5c636814f06f527060a78ad6937f053c1ac499b933600bc0148aa493372ca40138abe8ef7052422d439f899613341cf4387805e0e1c3bd439f8a560e7a49fc8d511ae121c46e493d84c601fa473c8e705d20b8c46248e791420b944b548e593122a4a471c4e915c5224627a8f8a83231214352869d038e073c33f81af03210dd61318bfc857f0dd401782be911700bc50f4887805e239c0834191898e132460081910912121c49d48858c7e2d32241c029090517762de8c188917132c2648bb321f2312a228c5e509d23a4a200c89112750d6e830830886b339ec017838686af310c46f417783d217720bac1f10c0211420abc0b10b1a3072038c485220e01c449f8485098e071c0e784c9099a24f453a89bf074a06bc07a811702ea07ac098817702ae1c643ba888514f20984471901514da0fb44454177899201c449e8485038e073c0d7811702ea24fc4df869d059a0b9420088e280e3121426381c7039e01c44ff81770362122a0bbc1cf1e0501c6263893f138213345348071110e0d5c26584c714e224fc4e08071110e05dc53f8601099229dc3268343099a29a425e858d14420984511832703da0b9c361904306b501c626384c914ee19342668a69099629c40ea86ab04c6096c12f8a7d1336288c4c2858101620c9c36382e300e20d644f187710e861d7c12990031d4d05de26384cd14d205dc1abc99b04ba27920bbc4c7099a29a405484c914ee05dc1a1893f1382132c53884bd0b1a28841308a23130a0c9c0f682e306ae18dc3bb8217043206f44f18131122e2392510c4c7099a29a44f2c3ef14f924fe24281c7039e442c882848a8b7f16fc51388c705da26a2471ca21090e28a20bac17511c5122e26384c9127a2a0453b848b127d24f64f28941090e24f24f2c489091a29ea4dfc4c7099226fc4e2404b8082010c02548bf8b7616f4606910d173d11d6238847491233fa4492488f917e223c1958890901f05fc4f28381101d0c8e17b83231e820b1c34b8c088beb1b5c604833e8bd317d42f484fa9d9b16f428286750ac217943ff8e690e922a1a765c0bd0182043275ac299029e211a60cc5090ce609ac76a49bf937e2702084c1090595177609885dc8dd705cc60c405b80b61baa62bcc5703593ac60bc81ac9d5b07cc78d81aa9d4b03040114e5f89661a1a729c48712f13846366868496b71aa434d8640901f12d41d683c888a30b9c5ad880e86d70dac22844d786d6135a201c36b0805092e1b5824a82f30dac0bc4cd186d6430a305c36b0c1532a61b58f9298d70dac89c4c6786d6413a0aec36b02b913961b584e488570dac2154c6186d640c262ec36b2065316e1b59024821b0dac0864c5986d63e7a62bc36b1fad314e1b58f22989b0dac766464f86d6193a09ec36b027904ee1b5813a80470dac01144fb86d613ea56ec67309b91c3e14c87f70e1e2b72415c82b0ce61c0438287f70fe617942748826989304c45884c4786c6299c0168f608f4f1e9c3a74c458a0e20b223bc47708651e9e3d383f68e63037c2de8730962307a45884a91839a2a4261bc1e5186d1d760f2875c92470d444914c43846a4022620c653205d16d636185b4960f0bec5834909818224224c5c2fd13151e360f8878c84df05041374c3b893a3bea05fc36b017d1da6260876896a70d145a94c378d76311a5aec2d516b91ba610686e893cb12744f245b585e616d20ddc2e5037530c619c8f2a8c13130c3044b9585e62e52496c32712591d5616c8754985b1b0c7584c29817239ba068c06701a13096130830c983f07fc26c44998d9e126260ecf671d6a094a60cc48b200d305e2138cca982700b482f4983843215044c14c11896643f2607c6cd0b65302e1e68421079512be2578e5298130704757415383ce019c0a94b2783f23d4a191c6a10d322c9c1914c0588863dea48ac02f0a122452600ca5f126a122c5294a099ef628247c6460d8c1a14e25fec03500f52fae19a89408cbb0dac32c865d227117166548caf0b8a33424d5c33113552f5e0f281e303c221d25e1c1450c322f0a28cc51906ad2efe284837c977b1b5c1008eae940f1b2c5034bb58dae1002322c34102e64302321c60f059113b6322864309d92e9e37a806a973b195478e46278c060b6c3134b8383d241d257ac0fd20f120d6196848915e91e3e360853c86df14043c787d886d70dac1b783cb10692de6098854896ef0ba417a89b896bf0bc46314b4181ea06ca3e5c3370f95068e0f18173034519ee32386bd0cf52cee7f588f09523073c35947efa12e1fba4d2c17d063d248e4d289228fdb1aec548475d8d761d72162c275058a0b0c35087ec966f141c2b98e8310112cce0f482ef20e908962928224965f1a843404b27837e3aba1b0c1f706c12c96198903a961b16541f04b0784ea0cfa57fc60f058a3cbc0a14af582e2))) (q (q (ReplayFast.packedGroup 6 0xadc336868d03210ade1858509005e0df43c187f700de238c2f2408584120c2c284802f06fa1e0c3fb87870e261df43a4877b00de12f42de809b01be088c3e782b704e617940ef8345043a063c7d58c47010a1d9a099c30b0a1200bc1be87811d021e0c3fb877d0e92019429d806f026615bc336868d0b9616f404d80df044615e47de468d86161424017837d0f0e1c4c3be87ab0f06019429d877b0096018403780e10b7639dc7a284071f7a1c3c0c988108b9701bc1858509005e0df43c187f70f023a0409981910adf15bc2a3c4e90bc9064633a819082670c2c032806f0b42046c30d8f371f7a19d42de85bb0321033e2a38b8081070c2c284802f06fa1e0474087870e0a133426380870d1901963bd830b005e033c09987811d02019411b85cb0616140c02580830d3a31b40558bce8107012c5c880ab16e10196185802f019e04cc3c08e810a06020c0328c6d17221a762d58e8880cb172c185802f019e04cc3c187f70c461f342dd80648b970c2c01780cf02661e04740877b0b961a74032c30b005e033c099877f0dc6140c032806f0a863ef42d585bd09151a76185850300e211142a0841317023a2462545cb8b960e84185802f019e04cc3c187f70f0e1c4c3be87ab0a06012c030806f0d5d172e185802f019e04cc3bf86e30f061fdc3c387130efa1eac2818065009601840378071088a172c61e85ab0a861a740418c3f0c46104c61a86af81c216ec73b8409212a3d1420381df1eee04c47b5469d819e0c2c01781330b9630f43c187f70ef6012c0388445046e2f140558c3f17be2b0c2098c348b970c2c01780cf02661df4736878900ca1dec037869d0b5615042e583ab07aa020c1c68c6d00123ef427483a88b97012c2e58c2e8d3b1abc34e85b306160dcc1e58a3888c30bcc230477b898e1334302c97b12ea0fac1f6897d04c6216a1ffc3ff0c0a10fa1cfca6b11120fb453f430b86160e7a377c26322750e7e5bd8c1b0ac22794610839f0fd23a4c5ed439f96f6306c2b089e5184214141058af70096172c601839f117e39a43ed88230a2a14941248f8b16ad1a964da89af07d60fb44db826310c50dee27b84f30aa507664ed82191329073e29287da838f0334416419197ca44345cd409b8a122702025c9e50096064404d8bd300de01c422284c70996104c212845b178e2c7c210861b0b763ef45e0419193ca01bc0388445039e10842098425133606440e381d91842313c5a180e106f5076630d806f03b22ca459885bb1d2d076630d806f03b2303442385051835076603785091d6a2bf450f819b17c9071e4f28071088a108421281910136073c02581d90d3a071c06b86a5019a210442482f11d5e210a352c06f15b62bdc58790ff137d06460388445084a10844cd8413039e2794025806f029e06443778b2916621e8428485bb1656010c74b82f52106033456d41cf93ca2b5c038844508262b1c2dd8421084a266c04d84c70996116c30d88f48137012c0388445084a3c62025c9e50096239403884450842104c3528c208097026c06786ef00e21114211841300962a845878b0915fa237c3c187f715862bc2025c071088a104c211809b0dde00bc1b180cf039e1df43bd804b10962e2c62580e108dd212e04d80cf06c601c422284230826073c3be877b00961e1c38986ef005e212c5c08be50336243a425c06f01c2041c237819b16e91dee0328ad7158e2b4455686ab8b761c720e7c8df06f22b4204dc30b0c7e073c14f82ad11ca0b3426384cb0ef601c422284131336026c5ff86ab14d1026e3528bbf0f023a0404d8a771645026e037809a8d4b2f6c5948af718362b04606409b81360d620eac8711096220a0e7c50f0d4a073c10a801700360c9431f81d48d572edc6368b0f219a2e420eac1d51f0e097478f41d583aa1aac53682cb21420a0a536c309144f098408d48f580de2afc74b8ad68a8f44345b6439f86c60d94601430b80e2108422242898cea2b8a037ca2700e2111453c806f083a44345db406f94f20a24513828711ea2edc5d28b9b01561444558839f019e020c0378eeb173d01be35581d5042e0b2c11c804b00ca0a244728a271636009c143850311be1e1c3bf86f90dc601bc2a3814906150e7e14488e5144e2c6c01380e106d20a1c7758215173e005c1cf8ae71742066c0218a7d16d923d653c828911ca0a1c35281cf14f60c945368f5b0a1e3bac10a899b002e006c1cf88f518662d0c6278b0f17222b5c6108365008603840cd8a7d88de1bec6094a6d8d4a073c1928a7b14f20a1c53e8eeb0dde00ac0cd8a93019e29b46278b9115ae30841b480e10416021c0258f6111bd2a4e144828701563bac5c88c21121e31b253ec6a5039e0c9453c8b0f14db0a1c2888a6c94f729e45ff8511050e1a940e7832514d929e614488e50996132453d90f914f21bbc14d8af10992132c14488e514f643e453c86ef05362f942dd8369019e1404032828716ea082c53e87db0efa3bac5ed837917f129f62b08bf894f7289c5cd829b163529e6143850f0512085400b839f1eb62394775899b14f20a6c5f28abb17b62bc45ee836901c21424021837d0efa11bc5ba4a79850e0a247ad88e51dd6266c5918b290a120df43c08e8114ef2cf453ac5090cea1a4c58b428985120a1c4f28bd317760a6c58f8ed10ddd29c6538821494db) (ReplayFast.packedGroup 6 0x2862046c567011a0f543c583aa943f08644ea40478ff6011a50ec029206e01aa503c34d09f6184c067814293cb26d469789a693af18640a282c9053e2722453cd95199208e471a489b9136227c17388a680b7016c4dc82f114dd22664478898938329744ed908d126926fe847800082eb28cc51e89ad141a28ec0ba8a36935f237446288930f962352163c613058d266e0f48b6892bf184c16549579e4a40b24a7c6bf0c5525360598c588227044c01149178d4215b430940f181e210ca393c0fd0e4d24561d88e6e835b07d40d648f58c2601921ccc011073123b64b5898115aa25ea472c60f05f6281a42ac6cb056d210642a884091c70be47c8485585b22152470c2d912bd1856470861509f522fe1f68a1c908707ac42146138c2e184c27d48958ad60192444c6330c7a01922e8c5d10cc1212e32785f290931f0422d484788420f32416c1f30355206679881069023182c32047ef8be61a8450347e58c1e19022f9c5f30fc31b2c34047df88963dea0d7c1cb038606ba3e6c6a10d2e19022e4c5c911bd051e0a3804a8f4f1e9c11147b584f20c323d0c50315f11dee020851d21211dae0af816900951da677e90768ea30dac23c472f80561c443818ef68a9f190c16485290a9d1cae7408adc8e4310546a9470f850e0a02380c76b0e011ba683b846f0df519f617c837482671084099444581c2066c01590eb00050dd67c689170a521552099c375003a1f7c09980d5088a021433e9133079a419c1e1467d8266098c33e837502660354222808506960d34286801f0aa613dc1428f5b036e19fe21482b08cfb17dc7ad4445839a143433e84450d4214a420e856e8cfb16bc77f4445839a111434b85b1083a046a222c1cd06ea00743ef8065088a0f3423cc56b078511160e6806508f20f32099c07f02d604ca120c261061104ce346837500a600d428685550a52322c03f8169084e173c2d884550fbe14ec030813306160d241a786a70cfe17ec1204133884e1a34850837500a600d428685550a52322c099807f2266173c2d785b108aa14ec54884450d0e18e2222c0610cc61984130817f04ba19f2099c07f06ea014c01a850d0d1a15542948c8b0b9e16bc22a8051009e14ec03084450266098431c82570cf91ace08e82b08d1b115c03f467d8cc6090231dd0e306bd090631d864d0cfa1a3412086af90b60fb44ba468d90ce0fb44eb424185ae0864120467d90c219761f689928c9b40a4438463b9f4a25ec43e89db1486265450a82190b1a0b5c31b4639910629241f68a5e8b9f173c03f46298a0a19cc3f78adc8bff0d2c32e8064876b0ed423e4375806a01f41ba85cf88ae046a0c2c48d090e24ca0c0c1850302008a2e5c50d074e00d419145c7828203ca2d4cc5d01ad11a60e18f9886e30d3409f804a86870334665424184824384754432387f2446a18cc97d10b625ec1fc8956855309d419140fb889a2f0a022c64d03ca43d43e887bf0fca0d9c0b984690fa61c843af87d50eae0d0c36082a906e20c6c18c90ef200e022407d80f70dd2267473387b5008a1d4481080e88aeb102c24e90348adf14342aa4557817e095a139c1cb1d6e39542cc83e6808f142401685bd06ca037c73d809b052613243be878303be3a5c0c787490fee2bac13985e5025e192435b867d1032201423780470e5513362808e5c89970a4c57544c98f9e3b845df41d9869e0d340ec827c898f195434142e18d82315431c82e085b7150417a862880b7395c4a689b905b6253a008c01100b512f60088fd48917004462b444580222bca20ec0110ae9101e0088894874700442d443778022171a185c0111ea90ade0088c2a843f00442ff41db80221f820c8c0111dcd04ce0088a8c819f00442e7409d8022404a042c0111d75020e0088f1280e3004431d406f80223132032c0110d65012e00881da800b0034002809c802313340258065010600445a8806f14422caa037c04b00ca020c0088f5b010a0c2c0168ed50f023a040378a2116360a9c5918a75168501be038830b010600b40428ed50efa1d240328011009601bc07482b31e1628844f280ce80e3019403884451442104c59840cf841a0c2c041802d010a3b543be850700ca0d8c5898b430a4a16f48398b16810b28840328b3c81070194038872f088901964f2806f061600bc04180e106ee1e1c389810502921c143be806506c6012c5c88b0f08de021c04e803b018a2a52041c30b005e020c76a87870e0a01940428b91161e021c4108bfe810b0c2c01780831daa1e1c3828071088a10745c08afd010e20845f2408380ca01c42228c6d083a312a032c0650616142403784c7099616ec7a288ed1f790196041848b06161424017837d0f061fdc3c387130efa1d24032853b0ef6012c030806f098e132c26485bd0136037c48a82230f9e09cc7de85e5068a0e8c0ef86b70ed2204461b8a8a8107132c2648083010a033c105856121f60c2c284802f06fa1e0c3fb877d0e92019429d877b06c601bc2de809b01be088c7de85e50fb61adc10f8578819f020c1858509005e0df43c187f70f0e1c4c3be874900de01c406785bd0136037c3e782730bca077c2ab40cf819e02161858509005e0df43c187f70f0e1c4c3be87ab00ca14ec3bd804b00c201bc07085bb1cee42547a2870f080e3ef40ef866d1021020e0418133010a)) (q (ReplayFast.packedGroup 6 0x1ce415e45398a722ddc46d82eb115d14e6458897e88f303b41414147828e0d3418681c50ba607340d582cd0766427c23c84530a7201842b24539869e29e41324479828e0d3418684530766051c0eb86b1069a0c3403f83e704c60c1c35385f3038a174c0e681ab059a112c1a5834d00c2222448e89ff090a0f448338184863b066c23c414780fe051c1878211061e0a7c18683b301aa034c0198b59153e2f244e0813d010a1f1413c86990d52245c5458b130f163d7a0a3c3b300fe034c13180ab00660b34030863f0c7a18cc0a385131dd62cb420a8539053e0bec5ac8a9f168a211c4e78f71202e183435183210baa2c4c4e28888828f18cc03f825b01aa034c01982cd00c2051c183913f16b243a454f813d13a60214515831d031202747d68453135511de45c8a1b067224920a3c3b300fe0354069826305562a7c042814708ee114c59e447796b202ac2b583c108c611da59ec3e3163d051e03f80d5153e02148748b5904b60bec8248633076618fc108829f01a602ac1e5856b0c1a29a435184e50642051c2ea44798056412a238c3d1079611c423c4921947a283419b892e923f247c49088f8967328642a08a16924324842a08a18940328045148329128127a624290d291730cd4199893a91131fe44688b1b1622312409788b918c627a218ec63d063a2222539d045224226ea4d5c1851355271648f891d07d62c6c4e287f893ff032c3fc492191f2247c2a08920897b27fc1958a8082bb05742d94031806206a40d384bc940704c426049c5866e280a4d4ca730b65243659c89a9121a0cdc4e24b39967228a419c892696730ccc5f54b37894e0f42368c1c90da115965068263125e28dc58f856518c60fe479c8a3c95171a6430c8a8a9457183c16582fb14563d9244ec4ef1e8503be0178f4881db03b407742cf913a0b3c44f4b318d5a1a7c32041ad82fe12840d648b192a20bb445042d385d20b4a44ac89511620bbc4d44a2f937225442a089b6916715a41e042d185d20b8c16888b2918f125c879489585d20b8c46345698ad222524d5c9ab0196269c50d88c5186224920acc0fd02b1159651b88cf147226b449786c50ac927be86f83f892df13941fc456b8ad215ac44448cb8ac21da23d2c7a507691ece51788e70f66269a44dc8cb113625bc1798f2c92df27bc4b748f5869a23d245ec2ef05ae22f2454c8a911c12cae30b8f8a80e719e40d08072909713d427885528ea32d645e48ca8881b424c4b94147a02e112c206818b028d14e679c853910951836444860d07f21d42594c6751f392c8e0cd872e963f41ac51b4b1ba03a24d24adc33713d522de45b895a962f07140d54b1389ca0f9a511c9731476150451c49c1953e116c30c87c487570eac85c498583d2408a487c61319511b460e081aa8bff1b4c2ff469d89fe1a7232cc2911d9913060f184c0899300bc26446278d86189a325c02d121d191601b864a8b9719644e041e583ca3a121dac5cb0265061e0c383b4898f1b4426345f585fe17d225fc029097d13062608644917f158459b42bb868a0aea3acc3450eb121ce43988bf144520fe41f8984961f3a0c7444ac39b3e37ec2b08ac294d329a41e54b0987960f0c57ec49d07a12be657c89ac916f3a8445b4af9947a28ec49788cf146a1c9e0ef872693a71f144e947b385de22ba074d0bd0f6603a24abc9570aa92bde46280fd12492bce1dd83bd09ea2b1e00e8230945f239c4a849f38d8228ba4f6c613059103be077804a91f723ec48e49c184f60c8245bc8c705ae22da4b8c8fd13020cdc4b54961891a28f247dcff313d923e647d88f891c325c446648a991c222a2480c9c1142923ee4b08337065225a247cc90111f223ea4d5ca5f11ae285449a8ac7136907660ec897a934326ac4d0492d925a27ca578c32913f92bae4b5898f043227324f6c9ed124e0cc45144ae79216269c19b89ba808b122402246158c2a0192571c12f1fb52b760f1835e95b70b8c17889b88d0b1a8c34243a382623e5218ec31d07452b5e8328e8895ab2b5466382351b252b5611d823719292b4608c810b00452b1e35e912a86e30dc40488c6095230d2c5484ac38a0e43b42b945e988460f422c8c5910b2617a45ad4083842e08bc13e8082957f16cc7468714957b1a5c35185b287570eac46282f111b52aee280877a956332fc11c8d8e910f00344434aad9b1208e46594aa594ea0c320c2cc01030a24ec2448a58954308c400e8750952b26044bd848d11f92a4e10180d6952301f40c0876a81270724049813c951b28dc5068a3d18c624ba4e9c34d027a008c02580ef05951d1e058874692e325c416e89d291732a3445c494d8d763b8a10fc1f51d6625147bc80d7043e25324f3cf79035919be281866f0a8522e645c8c4913cd2a360978b10828f02140a34a7f84321702471c27511c5287e4b98a1f1321232e5bb8a7f05c60bac4654a7f94fe26e23d2c0350f492a2e7b8845a94ff0bd417888ac94fb04c45ca45c784ee171a02dce5700b529ee70f8e371b9e2ce46b149bf89fe08e428e89be94f31a7c35885b294ef1a648724a7585922af41654a6f9e52299a536cbc308b51dee11c877a94d7010c6224a69878611cc1e84a218122100c1e14847908e0e0a3c9c0271d690f561ea83f70f2641c23c5c473077902366c68e05011a381a1d5c2f505de) (ReplayFast.packedGroup 6 0xa7c0d448c98a82296a415c5051055210e2868842904b0d2c5f3891f18a1012e073807703f63174630804b01220f32207cb4921f207ec207882518c1210e7fd83b48f1b1e3442148758f1a23240f38874806300c478b48c98f1a210c4644aad9b62021c68c4a99805a31ba54ac6591939210e0f78842845708ac62d49ff93fe299a3d7c6a30901023e0478b128e6312843d74221852608821b8c1fb06e115fe14987308afb15f42bf87da951f28840d0819f19bd0916043905f1de60912093c019024d05ee0bd8ffe95170484088802294571a6c7574a219a9a37dc0ce8d02940f07e47e845658d3215924ffc02d159921360f7884c8577029c15d428b851636f2255c4ab0365274e68880cd19890d0e1a18d168ed3014c5fe45678ace1da24adc3e516fa256a4e5c8b109ca39ba4b4c9690611271600d90d109ee435a4e0c6d51eb126ae0e583e7144126862818c06933f22c41f34915804622c448a43998ab60e622d6c6010b5926360ce81a11ac525d600c821492e3268c4d38329121525a6309810892b70f8c1f080c1213124b625b81b29247072c0e181aa923b062486483c087371adc1cd4661a07a1984802893a8cc30ce419689fc88031004330895b06220cc42004917942e298c19b89369207299419c893892030f9c81f48e191c2240c491892c91eb298c52f83eb1491238649189a11205236e42d897b07e225f2466c4b5116d111e22d84190726111a45bc117036522c605e8ea4915b04840bc48a99dda33d2193c327123121667278a3890830ccc49741a981e616a2084c1090611069e0d481a7009516b635f85ad129d1eee72d8eb911e904f609e82ca8eab066c6904739810e120a395c0c304c91abe2ab82648d5b1eec220466195e2286a0eac73911f2019c0ea464f82d619367a881468c2f26344b48219139518564db89b507e2218a2b2c6a10d521ab430a446b822e3c42167c1171d5901be167845700dd0e1e2d785fe859f01bc167811700de3ab4167c3870d9a01bc167826113be174c7c6861721963efc211856485af24d41f68930859f0b5c1308387059e22b481588b085af0b3c2d082d6870f01bc22a838704c20b421c3c46b070e0b3c130892115a911ae167806f04c2168416b845505a10e1e59b8387059e01bc130846a870f0b3c1c3446b94ee3e344ef428d891211aa145c28b05320a346a1428b9ace0a2c6e9463d805e00a464445658c9e1a0226bc6131f190b464b58971152a31f2167c06f08aa143c12e82610b5e01bc131855506ea14ac167913b07ce3b2c23442cf889a14ec2d083d11f8e121425a89df11da22a47d280cb139a2bac50c8a110272180c2b242c9892a1362037c06f08a60b2413083aa85931934164845300dd0b2626b826111360b3c03786d904c63dfc287855504ba14a431e84d903820b24168463d892a12a457c44d780de3dfc03782610db21684167825d0a1e15545f88529214244cc31e81db09ae136487e81c105921d522e1c1a11281135e24a84a90cc20b143aa42cf966e01be26b82cf0da6170c32181c11d5e1ecc03742cf80de170c13082ce80df01bc1c3c261070d170e26b806f03b31b4c2c885b28283309c70b86771c1d024e420885880df135c2a6854b0da616bc31785ff04ba01bc1a68643140e05042e1856903a2083c049406f84ba098426b86350b4222dc167806f04fa038c5e68ab317a2141c40481d915d61e0439580ca80df135c13088b7059e16bc31785ff0a9a152c2d0806f0d5d22de13085a1116e3c3431e48c3956e2b4c33a8ace916f135c2d78261119a230c45b48cd89ae16bc131825d05a2230e369862f07a20f2c2b4842506ee31aa424c47715cd135e130884909ad1e862b090a289af135c326c5a105ae1e8226bc53b0b5e44cc850850f08b6135c27d87c10a56098422d82630b42233445483d11f8e230c24284b510363e94065864c919b41b44ea8a3b119e0b8451b48c387a22c2420982069093212440b48bd8c9a28523d0c2630b421e8442d48899f4a240242fce8306f90e1e2d082d710be2e8c45642d791120b4c1c382d71173141c5878a6691632e8c42f48ad84c616843d0885c90bf098c2d087a110b2032c42f415d8d9a05723d0c8ad0f4203346598a8f19251e8663a8d0500521e8467348ad9972033468447a18a3a1e821bbc0cf06ee0ac23d0cd090f423412455cf1d18824452148c291053635023d7c40f0f5d22a66588df31bf622fc6cf489980ce32da2fcc25d16f917ae2f585f909f5223e25490fc911332ec6c682391c251d564678a1f13aa28ec50689210ea91f162838a9906f9174e2e9896b12a20b9e173897e85a341b450f8c92859f0b4416790588f1744641cb46af94e61aba39cc88f1132233419488c28d5f2b0c6f9463d81c62dbc5e688bf156518ce47088bd1151080e42d897507de25f205bc203016d183636c8f888be712a434345e783fa1b6c75745e18d5e25ea2eac97f12b20b5616a89508ba72b6c50c82eb134d162e2c581e48b3b0f9c0608f8681871674061825685a70b4c638823b046a33aa1c3caad1bfd002e00583868287050c78444df8a06141c70942dd9aae37fc70a809b1b850b5e6d28c99047235fa169cd0918ea08e467341258bce137c2f04113824a044a167c2d3059d0b4616882dd115a0b5c45542dd85de0b744cf4565847e))))) (q (q (q (ReplayFast.packedGroup 6 0x3dec0618059073128067c3806e811b02346d349f59ba219cc6e6488584fa085c1a68349143a10a4442806e828305046fe8df70ce637ea15cceeb05720a7c039468984721a244a143878c5e0e1a4e8c5090bc9249e017892719ea221c6944927805e19d45df835b0f061e043fb8e810bca13a42d5857088ef11dc6b44099810e00ac06f819b08de026248dc5611d223a22443c561079d21ce0ef8a04907f012c5f8467f9dd6143c7ad865a83a319fc50085fd03a11f9e025845510b11cd636182f116c91bd64978a0d065227d233fc67f1236249a33fc3370fcd0e7e1cf887305e220fa2abc0210032155a32dc11b1e4a01ba19fc29906b10b5617d833e80fb16bc4cf40739a0201cc33f8caf1eb637bc019865b1b8a01f411b8d85044b014c03d407d80e619fc6578eeb1eca377427e802d00fa1dfc1be407d8dc61cd40398eeb1bba3d6c6f780330cb6371403d805300aa36146f0822505aa2a9a03dc07b009601f233fc0730dea2c0a039c0731bba196c33f40739a0201cc65786f5804a37c428388090f022be46e946b3819a3b4c37a908080f3420c00484be80e7221c6e98df11a0201e40628afb1bde16ac03984251bd501e657d8def1be200cc32d8dc50d66274403c8d8500aa08dc6f084311b391ace32d86b295f7221c50ec47b2155221e32d82b08017002c50e465b910e2c0c6f88afb131237bc27f865b195e00a440487811ba62be46804afb95f6374a581ceeb1bb92bee6a58df11a02066c57d8ddd0a0e27fc0438d9c95f73bac443c2ab110e37746a58dd31a02066c6f884211bd606cc343867912752be654c8d9c910f0aac6a58dd31a02066c6f882870a0e352c44389fe95e3143c29590f08cb737c45668def09fe374c32d8ddd1b3a34040168aeb95321e041bc465b959a37bc6e98eeb0556352c680865b1b390ed61ee83b4959b11ec7c24a99810e1cf437f8e8120aa02841988692952315842af8db494d71a6436d810894af0df44048a98945f00bc0168ce493e33a0474c489b896e3ee2148c29113e2356a1b0ca2f06c2444c2f8889a945f12dc87e4a2d8d322cba496c1cd162d0abe4969113055e3b42507c2631e4a282e03f806e93b314343cb48ad915a06c24b6d05f1f761a4a277ccad194a19d465740f989e613bc07c495388f60fd2355c3690d5520662de80df1031234e0f4860105e642d2451ca5b0196285a3d2cf3b046111ee13187a508f6112c08d484b8bee212a44ac349069a205a3d2c2630f4a046c01985270646114c58f484b912a25b445182e512a51e96131884b00962d6446987a5161125c62b082469257012c12f814691f72cec47748d381a60f9c13185268d0b1a6c342429385262c0a464ca3910ee0fbc51848b982d6051a45ac01b003e01ea448c30300fd210e22984550619210618689d708b5209652180b113291f864cc821913c11f0e0978a0e823f1f0c51f410f83ea06c4087811f034d1e664da890b134e24ac4d9479383ea3de40d5468f9272286452b87cb14c9197e50b893714aa1f2c5314655804e2aea23bc19b1a3104e64ec88d3027222d20d3cc5d034d10ae1618b2b1f210c9e4248f0f021b25c40868333064d103e15a8954880719543f0437191fa24e42a0893685bb1584076427f88063b7a125d0cf1ce507ee31a811a80ef1e6441140758a0a1e4a025c27f00ea07ec025811700ee092a163c2931c6d09fe025826308aa10447bc85fb163d07464d688410219059e506892f066626b20afc35302be38fc2828e3c82bf13fc2808e40821b3a7449240ed8a0a2bea06bc5f11cbd012e076804b03a202cc05a810d01a63c9a025c0ed04fe097c13180d700ee01d4548815f08aa1134025825b04220b74504868b058e2c4c1b8816685bb098c22b811b02be059422a844d01da012c16e84230bfa0f44511898711f637e216ec28704c603b402581490562103c32f8fc713be046c215891f1b3e39446fd8df31172340a13fc0d700ee01d4548816508ae03b402581fb0292098c12d825f20a244fc7b284f304fe0d3423c8f2084ff046c02d827f05ba288c5178fc708ee0a2a06bc1fb01ad03c607882b08cbf046c5118987085516a64bd88c914b9167e50a8a43132a24d45298acd14bd10ae6ff8e151c12355c070835881db05ac076416787962c7a076c16701d90e667bd8257018628b2076c04b03f611540b080ed053e083c1318f791d8616a458f80f308260f42135c50904d50d6e6798d290cb233f2076c25f01d90c6653089370d1e296a076c2cd06320d6c131845503f603b41318457023611540258149018a3b144768399145e2ce44a48b1b15fa440c60a88c8873321241cc8e271c3e29ac6634399909238d21adc35b069a07ec0b0844d07310c6613181fb08aa0c6407643999ef20e6218cc04b1f8d06a613180ed9d862c7a025c04b035207ec076807500ee045c2108eb081db045c57384210f21012e0738aeb08aa109c0d4837f1eca047403b82b104b6034c608825f04c6210c03a81fb0842113422b815f152210ac4238371063203b4131884318c2012c1d88825221e2a3c58d431984c60c641d8802301db03b40c2882486e309dc1b8431984c6031432f83190b3e282a215c15f20ce10aa163cf2111220b1a575c1fb03522514573c42902d92b3605884c08353059c77581fb02c205ac20a8f790072) (q (ReplayFast.packedGroup 6 0x397c03841818c7e02440e581c90072143c448913321423c94629805f084226ac1e64071839a072c0e480390a1e276408d85530a4e017c038818104fd204e22986d91ede136442181c112ad1cd668b8d15082a18a468744d5804e00bc63c4091836e2cdc156863f1cbe024413183d1090a027c5368c24813f063429d82cd06060be45148bd7111213543ea880d14521cd4065809f14311cd64ed80cb13990b867668cf081232cdc1558091036e18fc131853b05c20c0c17c882d124a213c49c88fd122607b4301873485c30a7c28781b70c7e098c29d845b1e4a405c4e489131272224c49a856705c11cb612b82648e2b1cb44098c54808f38847148d1517e637445fb804688e714142848e20812311cc04883ca88e7072c287847309ee13e453483e70b2a426a239c50f039a0f441e5847303962c4c38a847100e229a427a8554912322e412f889094af078c85648a9833e066c69244518cea141422847958b7a246a076cb0f09d203b22bbc19b0056037c2de83131d9e041a18ec0df0f2a15dc6d9831d1a3515de548802f0a0e3b543be87870f0239a43898e81020e15dc0cd83311152347a3cacdbb1a5639141898b230e823bb239ccdad007611ba380c50901be16f486246938b7a39f22e1cc9d1946132464b426b84d62efa2b3d131109d0cee2808a5683430aac3278693191e338c0128d65053e352415682b9050e1ce469e83130b8606846ba83c51ae203342b341a18cee06843ca87010675170e6718d65057210846ba8687036619dc2e147398d260aac67182ab0c9e071c3498c8f055a35e415c85011ad21ce469e4a578cee2b5a1c1c50f00720e0a0e3c1b705561a4c56681c70a1e0ab415c8263191e35a46b280390706108472f8d750cee338c0668882838f0aac34982ad057214241b98af10c7e2b34287811b1e4a098c6718a570efa1e246478d6d1a62365c0668e9f038e21dc21a8149129a0f42349c2ad05560ae41438afb0cea2cb40018693161f14142f28f3506f11a4e155869280070aac0018693855a0ae457d829f19ba196466d4003961e108459682ad05560ae457d86750a0a0a1c2f2880710061c0c7408693165e000c0d08d3a965f03140668f85165d2cee73084dc961f0aac15682b915f60a7c1438b0e965f0aac15682b915f60a7c64286591905002606680250df21c1403580091d292cb615682ab05722bec33a8505053e13a42de85bb19ba351c2bb87f10f0a0de420a8d44961f35147668d38950f39a43a485bd150d2bee15682ab05720a7c6a185bd041a14146708afb00662c3c6ae802d00f601540298d5f1a5a0df43be81cf0ac234da58bc7811d021a7469b4b0f95f600cc15582ad05720a7c6a185bd041a14141da8d631606357c1b2851b0b56246c69b4b0380aa01ea57dc2ab19c2322406682ab15f635746708d3719120ab458182b8839f0d940e74b03804a14142108f9d0ce6358257dc2ab19c234dc64482ad0572021c282848295af179479a88de810b021454f4a8f89661d324fbc9f713f524762c1825290eb021c283848287d3037c2de910886c30b341b040bd817a0fa23c6c875099e1e32455c47b00fd21360f884cf112e012c426478b8d9a22aa399c73312391296295878a81a7087c069811f1cb21a8c25244ad895a1a1a1e0c3ad18510ade36a82b6811f0f0404783ba93ef27dc1f589f8945f136c4bc4a2180960c1a3e1ca8f1442341c0cd8d548cd328f42438a348c9b108440a411f823e012c32687c30cd21f023e1c26304be1fe402588d1150a0bbc0f48061145e1dd438c87c302b52a161319056823f047c12f8263009623443fc82ef20ad047e025826304be1fe403088d103d2047c7c187190eea28be5c18ea914b528a651486c10d862852514ca5d0d922862512ca1507e2285a35cc6b90d8e1af454246b9944a1ae4514485d8ce625b215ccd7d05722bec6b543d58a1e1e5a03cc50300f10ae61ea850d0572217456b8d5b161e0f545818c910a1a0ae411a8a2e961f0f545818c9119ca010c3598d3e95af0f5415c81b6945f1e5c699485d9ff635ba1eac3d5161e32421eacd7d1af6339427f80251a7e359c2108d770cf206844b643778a0e2b5a15ccd3f1afa15845878c91057235ac01485a121450ae669f8d7d05722c3c648826304c233940668ef510ba0c4477590171cbe23e46b342b9961e32442d08b3f162e35ec2d785b10572356c11a8d330a1e14b467280cd145e35ac775825d0bf20ac41bb8f091a7e35bc16084fb07aa15a46b94a2f9afa16842838a2e857334fc58b8d7b161e32446728d7d004a16842b082b9214635aa58bcd7d161e32442d0823b09fe356c69f8a2f162e35aa595c04b21ed0ae65818c911dea0ae41898d66962f0ae46be8d6706263bd46724b0f960635ec6be85ab1ace2c3c5818d7b006635f427f807b00a634cc517897d1ad608dc2898b451dd6356c72f8ef10c9a0c0c48b4b0f84c616845818d7b1afa13fc89e8d33161e2c5c6b582611cbe33946b38ef11a7e3a243f48e6920aa417418882b911f208dc6ad4b17960635ec2d08d7d09fe28ba587c5a1160635ec6be84ff01ce35ac517cd3f145e4292581c3b51ad635f457dc50719ca28bc6b38aeb1a7d0ed623d83b495f3355c0158d089577033455d4aa7873a0f9a502c49508b52536253845a8733191c243894c80b3) (ReplayFast.packedGroup 6 0x1a1c1438073063603fc0aa841504fe378c5608cfa84ff0a7c15680730342002c07b8687063619d40cf824f855a1a1c00582ab036625020aac0731bae09fc6e340ff8a0a055407f8dce82ab00bc282837d0f061fdc12789f502a9093e017824e863737446f4827f8cee28f207bc29f01ee09fc2108dda85c34034607427f853e0ab403980f70842104c6ea81a11b8e2b0467c40f783420a7c156889106a61214143827f01c203bc2a980730b7603841a9802f01de09ac27786751b9e03dc67b427f853e0ab403981a1005e0a1c2098de51bce372c127c6750b5609ac27487c482ab16ac21a41258826379a07fcf4b01bb1e0c3fb87811d02114204dc4131b99022e264809b03be1d241498171099616f406f820d005e0d8c06e831b0ac21f6c04587150a2e2d4a045c03d01161b7a06ec603068a04bc06f820d005e0d8c3b187670ec21d5c40681bd0fea2a5c62a80af0a2e168c2ae824f0b1d027e0b8903b1f1e2b7c40f846f007a06f2038c2b31cb501b63a4829280bb066c554400b91220ab4005805d00da3204156889119b2332c0d0829f00e600ac8258ca280db0684013806d00e201741568e4b1c6e0a7c039800b06b6412c6dc406d8342009c14f82ad00ba01cc06f800b050e041c38686ff00da16ac6dd905f1a5501b680b829f055a0174039800b00e2224449b8263157a213c066834319ea0c84189891880bb002c156809f1cbe017433a80dc80bb017404f806d00160a7c15582cd1de214042d58937106620c447e826304ba098411c884f120a2494066863719ee33bc28b879480bb027c036805d001622440d0829f055a03fc65f8ca70cea16ac26e87e90e920a4c18985c281ff027c448842101fe19cc33a8cc481ff027c03684150a02224414f82ad050e17142f289f11005027e44880ff024a027c66486770842334a04fc2ab1de20684013812501fe198c005829f050e05546e880df013e041c15987090f56108420a8e311c5a102422e81850c9a210a0aac12501fe198c036800b03420a7c33b8027050e05546f4841b19fe379c066844482ab140406f81070e121c443a488070526416c188861b080209841b8412580ba002c44881a1053e0a1c7108ccd1bb6009c06f81070e121d2414983131b6103fe00582ad1cbe037680b893a80db002c038889103420a7c143806d1bda38d466a80df004e041c384874905260c4c6db406d80e2224414f806d1956331c32c8c9e80db0684013850500ba002c038829f055a0a1c03688190ce619d413f84211c3d01b601385051bb2373c33a80ff082a379202ec00b00e2068414f82ad050e0b34017835300da39ec3c387830e261fdc3e781b900ba373c6f68ba90cea179409284350b7216dc35f862b0b4a1f1a02ec29f034201b40058e7b0f0e1c4c3e781b9050e00bc08380dd01b6040c73b87830fee1df43c48071055a0d4c4488155195a2ebc6f3814d00ba360c6028ddf16c2436c1ec87290f72409c21f85b70bc505560aa81a100da39ec15dc7811d021e0c3fb828708a105560d0806d001639ec3c387130f9e0a1c0178e770f061fdc03882ad06a60a7c6e88dcb0b5610d420989f480db01c415683530342002c14f8287057e01ca02ec8df0f0e1be43be8e630a3a08e402081551286268481c82bb00d9002e02e82e1059a0a1c15582ad053e068444880710015056e11c8a88801700bc0af83d101221ba47a5877d0f0e1e0c3c087490e261fdc740815b0016066c22180731a56037c2d584dd06622a6c1e74443805e1c042a985ab0cea10d62a387c48017057c7a587830fee1df43a483630016345468b8cf701360a4c2de905b03be274430e862109aa1c74677400b9e961e1c382800b008f3b4c6d7400b819a3d2c3c187f70efa1eac005814901ee154c023905b0c36253421a8443133a38b207bc0cd0016052c07b818f1e961e0c3fb87870e0a1df401783630b563b4c2e48a6f1b321d2410684cb20b602bc1a286211ccd056e39a8c771996332465281930d3a16f404d84cb05262744097815b0e2e3eaa39ac19b18fe114464046e998f6057c404877d0f0e1e0c3a487130e0a1fdc374819b19fa1c0469446e99c6e373c71a8d1314f616f426582931da6180c4e890bf1f55017603881a100ba1084125405d855a068414f828718160f143d384ff0b561d5402e819d0e69017614382ad053e06843d384ff0b561d5444882ab12ba009c4e98e331a2237343bd80df19d20174712836500861ba46d54755833e066c454875519f51e9e3d3819f0336348a3d3cd15033a38c23aac6750b7a2cea170c2ad0eaa346c3aa829f19f21d5468682ab08ee1d54686828705c117762d5820d0bb91d56156807102be22440d0829f050e00ac0cd8cbf1b8e38847118e1f019a083406f85bd0b562aec6c7805d1c32177628d8da906ca246a02ece5b00ba0acc1e987a68aa737440cd8cfe89ab05c40d28aef1a261c7c28b9046812306740cf80911a1a345c68a85dd19ed09fe7178e490cea391a125c24b033e0674689424b8eaa38ba0c0c06711ad0586070824a813f16f47a6409180561352038caf1036e01c4048850f053e098431f84211e4a204c420829f063e098415684210d0e0aac0d98401082a18fc13180390a760be40b0888901e6213403e8181013e123431c4181924a24e45b4891280e3024444882ad0302))) (q (q (ReplayFast.packedGroup 6 0x14542bf4071808e0004006828701161584543807081170a1c0d0800d0122011c28280010cea01b42de80270142022c4e883e90ffe05243a484cb056618fc513830c81170a1c0d0800d0002011c282808b19e10266131804b114901b600680470002068404882ad050e02840af809900da026c2bb8db0813701b40cd82be80db16f401380df1a4e346419d80ef06fa03740ca877d0ce23e3c03640998002011c33a82ad0142057c00685bd03420a1c04580dd0cb233c2045c675013501c63f48570808f00040d0800d01be002c1568287008e022c0738d2b033601c4720408b8342000415680471a560244006800b07062bc47208e4306c6010c6dd80cd0131011e04f800103420244013800d055a011c68d90cd1b65011e00081a10122009c023819b1daa3f845544047815a0a7c00582ad0342003406f809101160a1c01380010a0e1ccc67a8ed50626249c3be878710de25945788e690e921be40338046815b0ab404f800103420034143831c813f0ab4210800103420244013800d01be0a1c45481070e1a1bfc5548d250cf2093a045c0010016224414f82ab0f26097c7bc831f0de901c60af80ee808f33d468e83130ac241ec121826d049208641598f0919d9000615680011c72028471185070122345c40487870e0a011a000c2870342003404880a1013e02b40388e1f15e20a1c0d0800d0122022c050809f015a3864000802701be010c1b28da908de1bec554407180020a1c0d0800d01220284239809f015a16f42d585dd01ee3862000c0a1050e06840068091011611cc04f80ad0b7a00042f288070e0603b2000c28703420034048808b0142027c05680711c3e02bc01380df019a041445d870b05661bcc000806b043a00ec1198d8e80e302bc33180a1050e0684005800d0122022c239809f015a067470e818d0b7a009c07f84cf019a16ac4df83fb1b1e1e7c2ee87491c3201c426540ff8976104c22e81611c3502be04f80a1050e06840068091011602b405786fb01db3b4c6d440af81420a1c005800d08e60a7c15682ab015e416c40086e301da29ec31f8a3a81db0684006874909960acc3c4809f0cca19b41438091014211cc05685bd041a0b340768d8f1cb638641b28b610a361f6c2ae860881db08e426640af834200343a484cb0566028414388910122022c239809f015a1994336818f03262f642de802701be08340768e1f015e386472d8ab11b1e01043598da8815f1e241b290db0a3602bc3ed855d16a503b60d0800d0e92132c30180a1050e0244239809f015a19943368bd517b216f410682cd0a762bc42bc8b4f1c3215740e7409f8142022c048800d03420a1c71087fb1c420d8c5f98bf708e616f401380df1cf60d64077877d029a052c7de826b0e921adc04f82928143002c073408b9a2a0a1c0d0800b001a024405081b901160e0c68640a181420a1c0768415084203fc68783211a2103fe12581a081db00340d08091050e3434056c5bd004e30640458be9080a104c5f1408b8a0a16f4013826b1cf63ef433686650efa022c3bf40a18a0a00342de81a10122009c06f820d00160a1c0508561015a03b40738e1f0b56041c07b870916c6386207bc1a10122009c00680df11220a1c7a6810705661c2c72d86e31b1e2ac42a240ed80160e0c68680ad801a13240d040a1801a068414380a10a0a06840488027001a0a1c40c86731a1a10846d540a18a0a0afa048c8910016039c0488cbf01da0ab466581a1005e0a1c00685bd18320d8c2398ab51572037c10682cd1936158473d835901de1df43c1878103be39a43a487db0fee3a0426582930bca416c0978317062a19b405081a508de3a2441180ad0afa2d4a050c6070e461c7c3ab87dd0a420af2048c891055a0684005800d01da03dc14380e7199e037c050809101ef039c14385bd0cea037454a40ed91223284156889119b2068400580e7199a003466483130526429c3a740dd805e09aa050c50701dd026e015819b103102460cd8c80801b224414f800d055a329409280730016068414380e701da329a006c0f700160e0c00681a1004e049414f82ad00e6371c07f819b19f100360d0829f055a01cc09280f7050e0b34006809115e22e5c5cc80270a0a0df43be87890a763724021838b16aa162427185231f7a09ac3368665169d02460d0829f055a01cc01381250a0a0aec1be400d81ee2bc414f82ad00e606840138125050e003428280dd06f9003600684c3053e0ab403981a1004e0494282837d0f061fdc3be878901ee14ec14382cd172e372402180911b9642542b184370cda19945a7851f07ae0e32048c29f055a06841b98891050e024404d400d8342009c09280f70a760a7c1568073050e0b3409a829f055a01cc0d081250a0a0a1c077800d004e01cc282837d0f0e1c140508cf6826b1414445837d0f0e1c4c73b86751e6e09ac300902709d21edc405894f0f89049614f82cd050e0684156807301ee14ec6e88891195a009c00583831bb62bc46ef8043026a37a42a980270a120df43c387131cee049209ac50906fa1e1c3b6877d0f1219dc0cf81351e6e09ac445833d09c616dc361862d071d03b633a80ed18e503fe33a850519f225b46cd40f7855a0a7c0d0800b01ee1a1c1438073063603fc0aa841504fe373c6e68dcb064316ac314427f80160ab414f81a101ee) (ReplayFast.packedGroup 6 0x17c459541df836a116a0edc2d7109d075e213806e837306e45a741d383723f9a0e8c1b90e5106f60dc81bc839f06e437841cd83721a520e3c1b90fb9071653989a5109106ae8088a72834f14ac3d841a581f215520d0c67912d9067612c8f3c82ab23741778a1a813b02740aa41959dba09920c8c691129d05f621384ac82c3115404f4085893a062a02dc05b0109043e02d810e82b7016c0d3403180b600c20aac05b08f1054602d88b2829b016c2b5414b80b615a20a1c05b0ed5004602d8010826b016c245412580b6107208ac05b080d041e02d830a81ff016c2ad40f980b6076a07bc05b0321033e02d80ce80cb016c03240ef8db2125c60f40ed8a7e1eea071c05b0d9a194c0ed40df9d7e3bac00b8a0081bb236c12f89810b5225ac46d804b0756318c1b880dd02fa016c0fa804b20ae032c208848521d22d6424540dd92d607c44be898112c60cac4b985ab0732034c4bc40af840a3f32056c1e9120d028e29a822a81432ce44b5409f8dde2c7a04dc1cb08f9024e09886c91d81024601a8b0280db000407c8214809b0004158403980023d92002c595201e1672001cd65000a35740018d4d0072013464483b5227a358c1ee8d2d1a6e357c11b8430809b00146ae8d6519c234dc2b08ed30e0a1fcc21084271ac2209c15c4005812232240028039227900160488c891aca141c1b18d2d00da254c6708d5f005a34dc026856106fa428c3be87870f1211bc38286e507de0012036cd6319c2359458b806c812335942838ce110121e1c3828ed31a6d00e601c80911ac500e623d8c8919c2359401c8d5d0a0e031425f80871a6d024601c8d5d018a359469b8ce10b5600b41bb403984c602446b180391d7e071c12f8d4d08f632240258d6513b2046c0738d2d0bee3bc406b823505720ac413389811e1a228447e8673058a054476b8962812302446448035012635942d5826312f9024e025825f1792051c69682371a9902466b285ab09fe0314670825b004a1dec6968b7d1abe028c11d8eeb00023532001c0031dd5022e2ca84a5161901e61e083ad21cd01c628e868880b7016c073803900e209f410b86a70d621a7c1a48eeb202e3c54049809100f6007c03c804b14f21aba03cc08b00e201fc44a8263179601e45dc4091811601c402d81d3038a2b9c44a80911795024e045807120f90246045827d06960d245598bb9047223e2045c00d00b501d6138854880e301c403a809b00b609f40e981c5069a0d240488b05159e2f3457380cd046a024a03ac08b00e902261b38089092501d603a809b876a016a03ac1d70d62026c1f3852b1cde016c353834b038a07341a4803901220e0c8598ebf049a0f140d88e110c3617dc2008429082a2fec55b8bb9164201d45f0409ba276016c81f86a701360f1404f84271d35027e02d913b01360f141a5813304fa07140e68349012217840d88401156e08d45dc409ba276016c1c0850d108d022e02d869f038a41a203cc34b0692247a036c50314cd016e04d80e300b601b45f78c5f21522c045c288e9175501b6045805b0136038c1a68349215201e4036905280f3027c13e80a1156602b40628078814309f41ab8aab156e0284557408b80b6026c0718ec7215202ac04540a186260282045c08b170a2c045f78c5f166a2eac01690cc811707140e681ab0a06027c016808b015e221c5fa40af84fa0d2c1a480af16322ec45c9819b046e25b433188f8815f0c4c0508bcd219a2c72050c27d06960d3411b840e813f09f41a5834d15da2b945708ae9056a0c4c11b8954811709f41a68b7316d62c545b782b5033608dc47b405b80b62b6434f86a70d0209f41a5834d069e2bb45728b0516162b8433a83130c2d016e04d80e306a61a7c353868104fa0d2c1a68349013e028462f8bf501162cc45e68237112a016c47c8115125902860508b85211631945f78e930cea1fa416e8e69166a41748578baa814300b41a7834901422dcc5c68675015e09942d0885f09b902be1a68349009624ac3198b6e814300b4443409f81c6026c1a9836304fa082404f80a1015e2b2c5558ad3118614742b082dd1d1e2a8c2dd8419158902be01680ad211631941448bee815b00b413e82170d62075c1a4815b0b421cb2050c3530d3e1a9c340827d06960d2462f8acf17ea2e2411c808711f206344ff409f86a609f4062809f0082028462f82390e7d0286016827d00f22e146328b2917dd01e611c8078813f00b45558acf1186141c7ce409b812209f410b834f069201c4132806f1156115c038827d042e02441a4834f04ca01bc45a894b03ae1ac44a983e7038a073444281ab1eb60d2c1a690a122660a14158834d06922c244c3834b069207445dc4091869a0d24000863f0611022e1a488b880e311ec759405d8a5a050a023c6c715b9003e5be89ee801b0004775400b86d203845a54001801601b41c18001001a011c00782ab08ed0036023800f00da0034050805c801b01b400583830122010c1b28047001e0684013800d01be08341438aad169501765788e3a808f011c00081a10122009c00682870a12431a007c0470342022c4038785014239ec00680010342011c04588070e060a1c036850f00e21684007809100ba33c2045c287001a000402385050d25003e33a85050b7a0c4c2b08293150e1d2c3ff873d0bbe25c430d800f0aa2)) (q (ReplayFast.packedGroup 6 0x73211ec2ad148e117c7d342238ff22c6c19b88f480271d2411185bd00261f6a02bc1cb1f5d0146116805700a1089e15e8880828b07a435690ac8137005c00e8227195101e652f8c2300f2220c14883ed14920eb404d8f4e80f3098c03c88f4806b286c52f8ffd0eea1cdc17981eb0d82186c16c89bb16ba27840a4845b0c32051452f8a1b01960044242803514c623d41f888831de2111c121403594be286c06580110292098c44183ed1492203c18787c1042e260401a823c85b3286c52f82f30196121480f40f384ee03ca163c03300fe05a4515911a85872df400242af94c20bcc50b406d800201b400b89c485170bcc0978c2d0c4e02b481086550a91060e0c1828a855b23bc3b98f7685373a3404f429596b61e8a149d1331e4a277c26b83aa851f23341494073851e373c14d8072851f0a3c163429384c21f9a148c88314be0fc453142738ce644d20efca65143627844cd88dc835f0ce437541ad8b2a24520c1c295052105f62f882ac82f7143c78f417582fa40aa093c17b024d043e0878b4682cf04fc215412184ea0b0a089c2630d1903fe81f83ad01fe0dfc1e34111875a396488e81cb082d03fe1d681831876272c1c083c8817b011c0088485017a0eb41e0807907121a8c2cd840b09023b947bc40bd84c61214267811f11ea123458d812313cd011e608801181fe02f402581110ca60a5c12f8a0d00220b9416c8bf1135a04844ea4011817a098c267848501fe0444008892f04be283451c82970ca6027c26880470eea1ee40b38f390bfa0fe41c2811301ea05d41fe840b087a28ca0bac0e70865044e07f84cf013e02f4088848509a20044329829704c624bc12f8a0d02ce3ce461483b907f217f451c80470eea1c645bc8a3308160e4c07381130865059e4d68167225603f40bb8061146604d6205829282433ce442a4111802225844974011817a133c04f80b901fe12140bf8121077200441fc86a30e620442008c485099e027c07f80bd01720044090ce6f0d463df2008c1f502fe004404f83b9151606b2088c1f5026a104205ec0ff099e027c2428859017a194c2ca8fef1d360edc2f580e3007502f6267809f10b203fc26884d3090a28f4246892f03be28cc08880bd070a098416684cf141a0d7c3ba87190f7239c44ea812105f20c040ba4121859a233c8368f82817b027c42c859507ce02f40608a8b035d044604f885903be039c0d9859502220484458899f07be09cc1ca83b9151509ce7728f7b00dd077e0bf85951212102c3e4847d0d421a5c1dc820715160e441b5846d01ce11d207fc669146a121426784d1091224bc07f8859013e1b341578e8c81ff027c05c8297069203fc094c25f141903fe02581f5025203fc72a82730ca2077c1c982428253012c1b0812900ea03d43c843499cde0f8c34d86a30a5e16642f58682867b0e8419dc4a707990c8e29b89508643027c1fc8858863b06cc497431b8daa1f9218ac47b0d190c4e1fc811e8617297c0658a1a84f7165c2c98595158e3e02118cf87213216ca0c5c60f1951050e42c8b0d227504ce35e84910cf5024627b84f30462257a028cb7d0a620f9a01ac03512f6394c4c0403580ce24fa005c64f00161a340058fb7001601fc028803500161da421084270d0e04cc81f8a771f1a18e44ef8140806b002c0288edd00fe179c81f400b8122114c76e804b084210a401a8f5f01ce1a640058751102d024608f8051806a144c0288091042a0c8c2f784e480a300d428980e7001a089421488471de2002c1d883af075a243c028845308aa3dbc40b4051885200d41da8513001a024403d82150646007c028804f05621aa42728b5b1d0e09ec0c581428613047c81f43038852000a16bc90313710b16287848e844b00cc11242bf8366257449742bda016298215cc84d17ae24a214bc04b119d0a5614b829505710aee2868f2481f33b7c07c42ad8d963102155ca31119e24bc51a8a0d10ee28cc51e80a914050a8e440888310fa21c45af884e853f3314717823b1bed0a4e7bc847e85131a5c26c427f8056009c63b427d87c2112c2524271874e0f820d0c0011d7d066e1e5892e820711ec2e7408d898a3a2201dc685181d002e1da803504da3bc4775809100f60a1c608803b00a6040c6858d8d1b4e37ec01580870412066c005893b011a382c1e2841f0281040e77884211dd60a1c13687c30206341c7068da30e5e1fc434e41038f863bac1438103018a098c138827d0342369213ec7c31dd60dc42fb81410b56251a0d0caf91a1206846fc42719dd60a1c13684ff0a0a385457c8d091bf2369420f8ac9209611146e041038f8609b403f814902061c3437f8e8104e213fc57c8d0920be3692138c93b0cf239447448d9e84db337c1388d4f04da321c6ac827d1aae024469a8d4d1aa21a7428d87e91cd241746a08ac905721aac390427d84da321c13883b51a9d09b66ac82711a9e03340128eeb1a6a09b46a6856111961c1418987f31a823a4c15382b884e3337c0168d591a9a337c69a850715d509b666f8ed31a6906660e7819884d71b2435d89f2849f098c2868a0a848707d445681b2846b3344092423386063b720a8cc1f102a0c3a041c6410f9a183c041406580ca0dac0a8422b896612a489d421d8066142c31a842708461ec45668a0f08aa14ac13188b500fa0f4489d41f18546) (ReplayFast.packedGroup 6 0x7a43ba87191f06112c519406d80960eca035c4270bd101a621385e900963d442eb826312e6233c51c8a3b130a2832020ca1f1446362a01fc8d705ea297201ec04b00660ecc3a886a907f100be42783f1126d00a60148e37084e00c2014c03d000600a4018800b198e344c0668e351bf20a64017882b020d00f621480319c6a387c2838d130062168453387811d023a246d640319c3e05a46898507007a0fd41128e271b26299c3be87890dca0f4c4648b37207d00a668980291c6a000401e800d1d92387c27e85111b5a38dc04384eb090638bc0188cc6805338d401f8e370156331c00680291c3d00fe01f800d1c3d00fe001802f1c560dcc20980f507a2092c18e402f9a26010401f8cc70016387c73d877d005e03841b480330e7201ea020c5051c6900fe01f804100d200f47ab4069807e387c01380e106d239ec3be80690082344c035806308de36b2035cdf91c6a000473d877d0f5641bc3c187f7007a01ac3258dac80d703d407e898d0496158c253860111e62192020c0e11c3e01a46fc8e7b0efa1e1c37c8713004e0da42eb8359020201cc0368d930412010436f806b012a344a034c14f067d00fe71a803f004e03842dd8299029e0414388880710521084717403f801a37e201ecd130226002c6638025018a00346fc810b007a2b542738dad1c4e41dc0218ba6807b36b408581130016056c3c98003198e2fb4043820b00960094062825f20ee227c04c882f111a1bec37e803f0326063c7b486f30eee01a401e81bc82b710a4089410b8226002c663800d1bf2053c181402980523b543c387050215044e70f815b198e00a40898e3482b724ac6fc81650066075c12f815a82cb38d40b28225198d05a666381659c3e00a4089ced50f0e1c14689810b9da636b2083ce2b083638ba02bcc0f01c62e7202ac055096a22dc49e4055927a045c4168055006605e202ac93d022e20b4109809f0b2a044c02a80572266013a042c22504c624f445a811703e63cfc108804f0cfa044c07190a1050a0132027c93d08ae24f404290510a2200cc03d804f04c60fd40b2821304c2098c08c84230bde448c3e18b1303b5021649e8263116a059411280851eca13cc53b8f8d0502074a042c93d08ae002c108893d02ca00cc03d804f02d2098c08383f5116a252c1308213021604640428b1301e3078404f40858b9603c424290d3119a0212085c10b127908ce13081188433125c7fb421384c63eda0f0c1e1062a0a520f0c1e104c6252c8998b0883c3098c0ae863904c222f475181db07962bf41d082ad0f79074e131807f0562074c22a81830d49074e13185950066446a0c5c225031601fc22a8309058e1caa0c5c04b07a2253454f83b30826273c3548b37062500fe01f80db0dbd054e037865b1e121b4c57f40af83a6054c53180af1471054e5308a5512fa097c43f86b7031624dc22a82591dba23644cb82cd03ce019c0a989dd05ee26dc2ed8c39035b11245274153814e0d1c0f3812f043240843ad871b037a06b40a9418b94c225f412f887f03c2084c13789b70466195c46c825913ba265c1a2812f04324084053818a84df1c9c114c45511b1084e0b98a5503a7081436e82c8835b03d40b78b2682cf04647d14121875611541d5804b0232007c512887082330b3408c850f05250466131801f0756277c2e9868b059a29dc7c68f9104ee0464306809b045222f41f28a0d075e06b410984fa823329dc47189eb04c621c409f82cd131e05740538a1b0c92042c2358401124a0d840b881d30fa2079422a8a14821729dc1128f8c8147165440d83e701820a4200fc9df059a0d9c1d5804b0ba60ddc0b385590b2a28ec0518017003e2424060911b133e0f7c7bd83af09ae0dfc03740a3809615642ca81190036008445a810b04de09dc05184691cfe2a9a08cc04b0ab204842ca8a5d035a046422682f107ce072c2348bfd07a23f1c2fd8485080234ba178cf7b073a14cc7c6416786ce0eac025837713be174c16682f10bc225cc226816714123dec0378f8d049a29da0b3c12112c61654807881b07ce072c0608ad108d2059c60885fb04ce260447d88fc824304fc4718e4d024229dc1becf7b00090dde11382f111b50d9e22a83aa82af21f443c815710c10d860f081ed12490d6e05380a913250d5e2248a5086a7097c50b434f909e21c444182ad10f501468078050869b04ac09686ec83a321c442d82ef1089062e3ab81d082b7012c16c818b075503ae01b804b1d7a03ac0ad434b802234ba1a4cd091bfe32e426f84bf010e3692180caf7134d0b961dd83bd09e225d216cc04b1e19058e5108945059500c60b1803080f3021c7ef8822806b0bcc0a4861b14be032c01a8485002201e40c242c38f86050449d42bd9c06038c6ff42898c7e098436b8eaf03862ef476e90b30a4e14ac48041fb80ce25f20ebc01d003201ea0d3c001061d05460e581c3051211fa071c42301c6109c1e840e38f6218d4071889d03f600040eb40e38c6a046c2fe86350f6244cc27b8423034e142c2d880e303ae023c0a8429195a211a20ebc7b10a5a075a068c1e701a109c62968fc48487183c784421d9f0e0b0c00e847083af08740eb415184e2054404f41cd828a3e0c02181cc81a3029c06841cd8d7a0d04755844111a6180428090890a3617643f186e30f121f6c27687d90b0a)))) (q (q (ReplayFast.packedGroup 6 0x133c0f6835102320d7c3b887430eee1c1c1a0825d1332029c0de845506a2046441e883b1302098c2d0807f11ba019c068812f025604c40968097012a2784528834d0dbe1fc43cf84dd07e632ec2e0830f042e275a022c65d132900d61a88a65006a237200ac089126e018c52d88371072011400a89fb00d2162c5314069808a26dc034825f00c6304442c4015808a26dc000806904b2265c12f887f014e01144db82a913ba00540398a6301520264031808922023abc36b897d14c20b7c6fb807b00fe226446c40a9868e026452a8089126e018c52d8069040207f443f88d9014e04bc3f640738bfa131a022c04500c6022449b8069002a1d34531833900e618444be8a6105d60c62039c8d90132018c044910100d20054039825f10fd011604c80630112440449b8069002a296c52a89fb065a25f4054826704d227742fa8a6105d620d46fb804505fa2362054c0690132018c044893713f60cb452a8a5b1d4e1d9c3eb872515ea2364308878f14c102260448a38814b003c10f408980d207dc00a806314b6026452a828f1de23c0412f88d9024627ec43f89b70972298c243832f00e73d440fd8cc480d301a4031885900e6005400583d080e701a4031885900c6296c04c8a5500e6298c243806910fe285c00a808913a60cd480b89b68113026452a8a63142e005449b82ad07420f32039c06314b6285c04c889b126e440460889b7066634ba034c09900c6285c057804b11b225f41778068802b018c0528a63002a012c00788d90112285c03984b503ea06a2044c25f002b018c42c806314b621fc0f780a514c6121404c8a55096a24dc00a8a170cbe245c15680951f4e04cc2af850507da3a2c73283a8802b018c0528a6310fe12d449b809914aa05cc52d8259132e00541a380a70eba026452a893702e6018c52d80a514c61aec2428339066226dc4fd82a913ba01ec46c812f1ccd01ee49b8a63066227ec19c89b7055227740318a5b0132295403d8a61089a1d645274015814a298c43f84b5126e031c04b809500c6296c1f681ef132e07941a3809914aa12d449b817300c6296c0528a630d76121441b88390fa21f4c3a187bf039e20147bb8a4701ca005409b812d149e113446c401581120054592879b103a0ea42c38250814b12cc25b8937090a018c52d842310b20d4c02588d906a21b2469780cb03760ca41668bad136e27ec5168f7280c702c453184a90162298c3678f5f10fe114c53080a5126e02ac50b80b108aa059c52b8775101a1ee438c877111b2078c04c8a5502e63e5c1a08449149e04c446985b5028a3e0c1ff8eab039e018c054836e816302ac50b80a500e608a2052c0a510fe02be007821f147102962298a610156285c22a88d902ce12c45318837107206b40f490ad0eea20343dc87190ef23e0c03381cc8133026405780a514c502be24c8098814b115405280af142e01cc46c40af813202ae22980ae814b126c04cc0a50132296a052c87f04be285c0558a631f9e0292056c3ad0f5e0f02055c87f00962364039817f09420e92052ca5b093e194c12f8a17014a06d400f88a3002202f406989b7066624da052c25f142e296c697834b017a034c4db893700962364329849f001e024c09a8a4e81330314333849d01fd01ee308891680e707a435e866306a2245c1ae87770fae24dc03d893700e61f2c1a886630cbe07a435e891706ba1dc43af8775101a1d5c3dc87190ef220dc41c8449092a293c2298a61055e29f40e685b5204e019c1fe828b206a03a447889fa80e707a435e866306a2245c1ae87770ede24dc04c807314aa3ddc1d0833b147101ce04c81e90d7a198c1a8891706ba28e40398a45014a21fc06680ab08a62982055c66306a2245c53e81ac814b125c22e84cf0ee21d0c3bb879d0eea1ee4062800f152602dc46383fb014a05444cb8a610f3e0ff42c68fb10b821e24736902716ce3a7c1ed409983d21af43318351122e0d743bb87d7126e01ee0f28a5a80e701cc0f486bd0cc60d4448b835d0eee1c9449b865f09b6296c2468911093a3db44fd407387a607a435e866306a2245c1ae87770ede24dc0398a5b07e6136c3cf8a551cda3ddc86e823c80e707a435e866306a2245c1ae87770fae079449b406d84c62c6c5de82d511ca2c1c3fc826711ea23ec4fb406b92d623f44c084c112f101a688088a280b7012c1d54053864a0c7c15387cc80830074584403d801e139c4a28642801f003c0258f51125601a423d806104c601b401e897d114225ac36381e906be1dd438c8041015a2562020c07312e600f6025847b00d224ac7a8800f00da0184131807b008200f410b805304aa01ac5118a3b119e283436181e90c7500f6020807b009611ec034892b1ea2003c036825b01aa01843e0805b007a28cc4678a0d132205bc518813103d20d040588198808301ec025847b00d224ac7a8800f00da096c131904908a6010203dc00b166e003a039c00b125601a423d826300e62d6c0c54073801e002c495806908f6098c035818a80db0eac18d8f0c80d71f3415b400f809624ac034847b001e2d6c1d98312801f003c0258f510755003e495806908f6003c5ad806d0625003e495800b0096096c08f800f08f6098c22d87c103160102034c06900d6012c7a8884b107d01a6034806b12e6012c4678f5100c2098c51c8a0d1666) (q (ReplayFast.packedGroup 6 0x1dd43a98a430b022a1412d8825132a29fc12989db042e014c47a80010096098c10b800f013e251401b825f0ff20b344da8b2b066a183c16580a504ce0db414e4053801e027c12d89951ef2290c025826311a2226c7818b1b00a627e44398131149a275c4e482671cea3a9c0408a52809f003c208804f00a600dc166804b04be225c50a90750ee21d7c3bb8725126a235c02d828701fa2cac183860f00da05f42f88a530806068c4fc844b090a3a9c21c826707f23dec0b1406d801e013c01b804b04be016c208893511ae0b3444b8a1520ea1ddc3928f7914be06bc529806d146d016e0278037000226d2029c93504be28540078f7906523e9478189f8809f003c2088f79006e097c02586c5009e2cac02d80530602012c01b825f118a003c2088925141a3de4166806d1426122476d4053801e3de4208804f006e2cac02d804b04be0c1c4a282cd1d521dc43af8053125e01dc49d86cb11d624cc2f884b31f8e100c21c83cd06fe24641fc83af01da3a9c133895e80ef003c2088037059a3de4331806d030a032a036c49d0159014e01b82cd001e3de4208804f1656016c631805280b700dc12f8849064e01b40864053806e0b3475487770e4a003c5958f7900a601ec02d89bb00ee268a03dc0370096237446080779e1e01b60f8840280b7024c57a805b02fa035c51a405b93fa28f4528857514b1014e0078f790096016c4dd805311b9016e01b82cd04be003c2088f7900b626b4475879880b700dc1668ea90eee1dbc0078f790096014c14b84b311d60f3446a83a10519014e01b82cd1d521ddc3928171200e024c57a8485002202b42258a4a809f000401b4049805208ec003403784be00da01eca370022434a01bc00f1ef2251401b804b04c601241d582d90f66190c5c3803d021e08441ea896f00d901260078f7904c600dc00a8049009e226c781805301c642cc29386870a5610847e3832080a739443f7810c809f01240078f79128a098c00a805b1ca2013c20080531091016e02d800f04b6251413180370096143c3cb80e32166149c2a7852b02720c841fc88f50ff205042428421014a2bf41118d2f0b3d016e2258049801e3de41318037002a012c22d811b1ca2012444d8f03021a304437a4049801e3de44a28049009f07d43c9810f036203ac0e24049801e3de413182230802212405c84671fb2172c10884fa806f3b7401b80e71f36114c2538429084e029402d82c2806f114c01b8edd001e098c5498f790166046c02d80151ca201247cd8471095e0c942004049801e098c0628a23069100de00790d88027004c019c00f00fd004e009816b009e00cc22a8309001e05ac163403388aa003c112872b0611004e0b580331eb6143c1da803708b2004a01bc0e3023615542c98213001e446c07840138002003c45a83f50066040c07183b500fa03c2003ccc9000e01240718ccb0a0a326c74487f10f0a004c7688eeb000639ec65f4013800e31dc01b8c9b0092038c66585051d121fa4734882304921584652820d050e0004658807712fa01ec64a82b50436004a03dc05d02f501de000800701c600dc1588429000e31dc01b8c9b0092038c66585051d121fa473488230492143c0a940078052012401b8ca5199213fc04a800d196231dc64d869d0fd21fac73487890dc641544118317049201ec03b8ad5046e2df466085430c46189430f8ccb0e8e3b1c210800712ba023203dc095005200346588eeb009225f40ec808912fd0126024807b000600dc6528097192a038c665804d18ee09fc7758cbf199211cc64d83631cf6158404382210ef9025e28785a10f2d01ee2d080490a1e01ec3cb8c9480bb090c02e407b8b4201246648c9b0ac231dc0718ccb085200dc65285bd0a0a143c1068cbf00f614947fd8cc0809300a42d58cc8806f012415280371dd63afc04accc9197e00a463b802d012d012602480291992025465f863d012f3b543c08e810d3a326a04aceeb000609fc0248cc9050e0a9c6658001196200a4311809509fe000c2108415198a330c1398c7680ef00a428e8c950a36330427084ff16fa09242b98c7700ee326a04ac0290b56000c65f863d1f7a138c337404981c6025465f863d0006099c63b8cc9197e332c73d87870e0a1df47348363156a326c32587a10dc20b7441190770326063c47880c70ece1d940de874501b62474024846e812b10846648cc50006038c6658c9b18ee257413f850510b902263118c1680f70d8c37340738bfa397c0ae827100d3039c037406385c60b9a02ac13f00aa11aa01ac883006a115c01a86d3130207b41a8826311ba05540338a3d00c618e42ca8e8d0a76153431d821700d23f0413e83af0762182c63580cf018604f43f04069806a1b4c51e826300c618e4746854b0b2a01a424e811080d3018c52f83511302055449d81ed06be1ddc3eb853d14b1018e229803583da0d4408c835f0eea1ddc38c87d7147a018c5328351023226040f6803514a201a407788dd00ce3e0a034c26314be18e487a8f4f075a1214060808b161a3fd44d44035889a112401a406386a2046452c8063061629640318035030a1134031803503e6045c51e8ff914be07b41a8811906be1dd440687b914ca098c52882a10bae18e47e08595223611ac0349001133d01a6242838508760ff4006843280c728f47e5893b02e6) (ReplayFast.packedGroup 6 0x460028f6f08a60eac0088397006644cc29d80051f9605d436c8b37094e302c071804f057615bc20a837f07023ea42c981bf0382070c02f801d030e40d401184010042243c0a081de803b14a41d083ab006644cc1e180f9020a155c5528a7506b600ac09c80cd006e01aa008c453000a3f2c0ba86d9157a18342d98f6f08aa112459b84a7181600cc20a837f1f520e840088c530382007410c82310f6a09e440b802b020a04e406480cd05a601aa01bc067135d00460028abd0db20f1455f8c691f51002e00b8090800b001422a800b04c228341668a370022032a002c261000a069c005400588a6098405a8005001600dc01e830e806f002c01c8a0d028e00dc4978005157a057477c8065097a001a032c00502ba002c01c82fb028e283446782cd04d6032c1aa848501ea0afa01cc00b141a031401b892f119e0b3418680d700721b240658355090a2d0201cc9e315c62a0201bc037001600e417d82611086001401ec6d3053500e605a800b059a0984506818d006e00e405687750e32233c588813102b2112c4de403981ae243201bc261016a0634005830f117200140ae8921000d0016027803701ce11541308037007a070c22480371f5200e4002808b140a3dfc7ae80da807b001401c803707be11247bf819b007a281406a80da807b004c05a895c807318fc00540378016001457880ea80430c342e3830e8017004c1308021000a00dc4ad8160800b004c01c80690bf200f4002800a807b039c0058e8d0072002c009806f0bf22e3c2ca86d30db61b341f381cb023200ac05a8fb3151900e60058039059a09845c7803c8073002c2ca80390da6152c318854d021a019201cc261214244cc7e282c50002143c0d0852d0a52023c4b4801b1cf203da01bc01300d1008605a840d0055002e00580010042097401b83bf003200743d2403789ea13c4538402184c2002c000802100320efc0b0814d061d0086005800102c200e4172800d0b42065c75f821502be13c427983bf004209840c4878b061e0c1c141861b0566183c16581c1024e1b444708007005200dc038812e807300e427881d7077d002e00583bd03ae002c12e8af300d1002e073801300de002c13d809f0db216ca042cdf30b422b0a005c25d031209842d080df02660214109800b062a034437a8ac3010d04ce12e80df0a1e039c071825d00de14b47848aa101ee0b0402782b08127024c50d8a1914220e6c462412f9b0222fc6c7412d9452003c50d4101816a001a022c1010c6e0112095c0f3084e0502046c033005500b6016802b010f368470085611a0a37cc043812b011a16ac6ff8f5b01c6380c32c8e931b7e1fc41528703104209b2095c50509fe0af2046cdf31b4215840438e890fd21fc47348703048e417441083111b7e1914136402d801600ae015826d005a10a4659402b811a32e40718007197a32ec282812b196e067c33c8c75005625b464c408d800e04ac65b819f197613fc2d58c750056023464c412b805a32cc216802d196610bc1368cbd005a32cc65d8c75083632d45608006805b32ec1b98c9918ea32cc016850706f21e0454c800682533b74091c2610179035e06b8123025202f2091c5f1201a048a094c5f10be5048e11a8c0e803f0d4400f409189f20242057c0af036d047e46687e7015f233422a88b704c20b344f4409d916e12d408b8923105a115404f88b7013a118c1ef409d822e1b4449180af08aa07cc27c9133013a0a6c2268f7b14d502be22a809f0b2a045c49183e6806b02bc01a40e98bee1b5c1448810806b213401a80e88227319c0b64111944a024a028ce5b00a1043e79e8eeb00dd015617c805481bf3d6c06f4009819a00243d483f6821b00640d0404f9312013a085c8dd020f26040338088809f013c50e842900de109422987df07a2001404f404f943a10a4138806e806b07b4027400f801e00d2017c00f005d0416007834e8207003c0ed4101801e055a07fc00f224d03ce007863881e3003c0e840ef801e089a076c00f064503ae007814281d3003c15c40e5801e0652070c00f0545036e00782aa81ab003c11540d3801e22f2068c00f073d033e0078566818f003c45a40c5801e1e32060c00f0c2902f600788588173003c46d40b7801e075205ac00f20d902ce0078d908163003c10140af801e2f5a056c00f0a3102ae00785ec8153003c3de40a7801e40fa052c00f04c902660078862812f003c4364095801e215a049c00f10e1022600788828103003c422407f801e219a03ec00f10ed01ee007886080ef003c43e406d801e21a202dc00f1101014e007886a809f003c429404b801e213a023c00f10a100de71c8d950a0201c2007c00f04c60052007c04f008e00dc12f800f0096114c54989451ef22cdc186830f016a02cc2148415070203cc011404f808e00dc166804b02521b1c02785ab119e114c5c18a3b0eea20342248eab1465013e023812908a600dc51d82cd0096233c5c18775101a07a402781910ff9013e22982631445011e01b825f059a012c131804f11a21fe40f486c720ea1ddc3eb805307d6016c47a889b1262011c51f853d08c229040be8948808f098c02d88f5006e097c3fc82cd0896032c0238b2a80b7098c01b825f0ff2027c16680a518c624c2029c037059a098c12f804f0ff2012c46881e920ea1dc43af87430eee))) (q (q (ReplayFast.packedGroup 6 0x150430d80170016133c04b803b00520cb4025405783ee3c02018c031006e3dbc4b94031806e114c018803700ee25cc80b8449015500c64b988fd00ee01a401b897f1142001402b8fa10eea203417986c700623aac22489768063015c450800503d200dc4bf8fa10eee1dbc2d58005066e00c411e8a2e80f709d458381c9063d01de4b98c1100ee226c45080d712fe0c3c03d88fc80ef12e4450800f00ee23fc00580fd09661d344b3832d0082000a03bca8f097201da04ac25900c101de005805700822dfc00188fd065a0fc404a40338066235c03b897b00ce0bbc015409d813a062457e8661020102760058069002a061414f8339126a02661f8804a809b084476e86d701d217dc00c8123075e2d6c026407b801603f4176804104d9018603080111ede2642030c99500c201ea049c0410026262a048c1ef03d6020200ec01d008a095a047c541016501062128041085201d61e880088083003c214800b01ea205403a83d108aa2834467890d008205dc047407588520f440fc84d90d6a045c40a845301ea283446785bf00ea04c4047c4491465022e29c8bb50f65022619c804880bf0474005403b82463a8c2148ef0800b0014007896b08921154229803b012501363e6856d102100e60c1804d0015007e608800b8072007c02f89a7102a129c005405f803e015c02f8adb05de00e422c88ae80bf00e422983510112017c187408980721154076808c80bf115401c401f813200e489289ad09b626cc00f8f6f134d007e0078069135a007c485833d0559007e00f89c11359007e4dc84550d8e0d0400788af135a017c00f80691f42136c3ba877113662034323808b0b4e071c3008088811726e47558089889226c2043c0ed010b0ce406740738512005a007c175096224bc4478f5d03ba07fc10288cf141a114c22485bf001e1dd40398a32801f42b483a800e80e704c438c854901fa26b2038c331005101be124801080d3019452f806908aa2372034c06b029201a40328a5f00d60b3476e406b80d6019452f8f6f147901ae083808903ce019452f801514361b1c1d1835680d305544c04065811201861f88014805f00bc49a4005800a0442017c005005d0056002801480bf001407f405d800a03ba02bc00512f9015600280e480a3001406e404f800a3e5a022c00507a9010600286b8807b00141b8403b800a028201cc005018100de00280b880630014058402d800a0dea011c005036d00760028526803300140534017800a046a008c0050149003e0028a82801700144e14009817a0016130825d001e005c0059133003a004400c845b027e001428682bb13d9001600b800f000a0024608801d0016038c02782b104ea16c48998afd0ba2143c0d240198016007400b80050f82186415d821d01ed003e005803d01c6007400c825d001e3c24019802b00de10840a0810a8033002c027800b01c600245ce85af0b62007400b82b1022a031c039400f84ba004c005801d007a038c004801700220014784806f049a028c07984210281002e130800b003a00240088005007a304400c800f007204aa00cc4210015003e008801d00160dcc01e802d000a0024608800f030a0f3468383a1019a0412005c00b003a0974011801300dd003e80b80048017007400b8011001e1f042fc80fb003a00dc007844d006600ac3e080091c9a005c008800504c217e4608901f1cd602dc0c2829f0015003e01b801d008200640208005001e10541e8400f8022005c00e845b00120474234898b210e01043458055000a00ec53b8abd079a0f440078f8d08fe0e841bf8f7b162600c2020c037003a0024008801708b6015400284b3093a10840098261005601bc7bd80a3001e23b407080d3020602a406687ca807b005c08c4039800a3fd47464037802e08ca018c0a901a60ab40814023800a08bc116805109ea0102010c18100ed0076000800880330184016837307a20012005c97b0dee25aa004c021002e004400285a100263bac0059133214219fc2878ebf0c26314c1668f2501c6098400c801b01ee04241e581a708e239e414183a1029202bc1e980571092001c0968105001200c43cc400b9dd600141e583d10046002c36682e10946007455f400b8042005c0118261034e04fc12e80371dd217340058196806f3bac011801704c2069c04e8011109200141e8848513ca005c008812d0026212400380051dd60f2c1d08afd020a0334018c3430bb61a3a011ceeb157a001400b8261023202147e381ab1091008600b824100260974087401784c2005a00ec019032d005e00b87a3003a005c0008590803b165c2bd8017003a004430280d30d4a0b8c775801301ae03cc19a8031000e08e402240178b5e0c542a6854b0da6001411a80e30c5e18fc09285ff06d6005c03784291dd60ac42e8814b1815005e092854d0a960074369802104ba08c45508017108d00862a5854d024a0dac31785ff0c7e08d401085d104ba0172010c62f0da600140a583ca803b1b4c746863f0da6001474680e30a9a152c2ca8235009e04941c3836b1816112c1d7837d0ba2030c15880de8023114c0028f6f000a004420a8b368023115436c800500223a348998021049a00744a6913680432cdc002401d8b2a0aec126801d040d004622a8010803b18642b2830d049d00462248010801f299450d86c3001d) (ReplayFast.packedGroup 5 0x37d4012820b10460d94021874100f21e1406c8379007637cc00e8429000d006e01883370656033c50380228033002c037801b008a017400c401b80260004001802b0016001406b8069002a02d400d8041019d006e19b8e508007004c0008027059e00cc00d802d0006444476e80610052013c1758902805b035c308800505c61164168401b8a1e038c016804508ca015c1ba803900361c3a019c0130002009c0088033024200be76e81fd00be00bc089813b00320ec4004402980920144014403388ae009e00980010062009c47382e900a6019406b80731126022403440278002009c03480d70756007c0944027802200c4009800100663b7402a800507563c34177860f00d62304031832b006e0124013801c806700c40008033012a002c01f8015008e0fc402d4033802a001407883f10065002e00082890015008e4608067012d00060118000800f004c024800680970924025400b809a002a030c2870125007600e806080db0a1c04e406b80f6002a032c2870115011e124804680c7026c03040558492015202cc05900c10176061806080af0a1c7684053850e14e2027c2870ba9010680b800a807702fc030403798b6002a017c9c70015009e05d80608023083c005400d9a0600946818d9f005237ec6f9882309fe1cea003c001005609b40138d031b3e37ec21085610f860912001c0630009000632780030002001c01d8287008212aa003c007001a0044007802e8023003c03a4007800201a40038453002200041438003000e0bfc0ce83050062005401485ab114d001e0348015000200dc018804f0052023c003404f80620054143866105ae021c2ed85411dde335a01bc00108aa00d60348015002200a40298050805f12cc0044011867200ba001c001050e01040088003059a069c0d980050062226c24280cb00d20cd400384530041004608f8003800a00d406b801100020a1c166884900d2001c067804108a6318c1b68002806b0004143830f0023000416680050022115c22a804f006a00dc1af87750e6e015c014823f0666085c061810280af00dc02980148003000400540538a820172025c6d70105011e0308347012200c42c1804b07e202044c1801105ea014c035805305ea0fc42a0809f00fa011c87a87d5101a0b6c2ed800b055201fa023c4cf090a123402380570aea0612023c057008d014e3a68a9d090a175c87a8c8d05b5012e00883f10102018401889830a8201dc032806d1822012c029406580ee0fc4040803105ea0bdc0468065182202d2032c0310a820194025c3f10c36133c00b8097007601c4025409f8d8218042d681b90cd623ca03bc3f10062)) (q (ReplayFast.packedGroup 3 0xb3c00c8017001200148888edd006900163d68017002600ac002806f001a0ccc01e800a8013004c0008007002200bc004400b9c2634240058da480130054007801f001100560038455003201a40028015002e004c0008007059e000c00d833701323e9200dce510029006622b800780260004001802b0062006406b800700d21eb400d8453012a01cc5da808500da361c211804a80371eb4009802b000a0cd46818dfb1b3e21d46f94019802600ac00a8031002e02cc2a08e131a1236940058055008e0082005c013213a00aa003c01100260004001802b0062035c0058069000a01bc00c844f00b2006c6818dfb1b3e) (ReplayFast.packedGroup 0 0x40098003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25971 : (runProg 6 (evenMask 217) (s25971,get4 s25971 0) p25971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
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
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h82 h84 h86 h88 h94 h100 h106 h108
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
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
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s25971 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3843,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z792 79),(R Z5679 u38 38),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2096,Z6535,Z2096,Z2096⟩,⟨(R u63 Z3024 63),(R Z7650 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z4866 u36 36) u100 100),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1285 u81 81),(R Z5813 u38 38),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2345,(R Z6730 u70 70),Z2345,Z2345⟩,(R (R Z3225 u94 94) u118 118)⟩,⟨⟨(R Z481 u42 42),(R Z5072 u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1430,(R Z6090 u70 70),Z1430,Z1430⟩,⟨(R u49 Z2543 49),(R Z6970 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3376⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 Z1756 106),(R Z6328 u85 85),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u63 Z2814 63),(R (R Z7296 u85 85) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z937,(R Z5720 u38 38),Z937,Z937⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6568,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3082,(R (R Z7695 u94 94) u118 118),Z3082,Z3082⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4927 u36 36) u84 84) u100 100),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1317,(R Z5956 u70 70),Z1317,Z1317⟩,⟨(R u106 Z2381 106),(R (R Z6791 u85 85) u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u106 Z503 106),Z5136,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6126 u94 94),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2607 49),(R Z7031 u70 70),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3452⟩,⟨⟨Z691,Z5521,Z691,Z691⟩,⟨Z1871,Z6416,Z1871,Z1871⟩,⟨Z2859,(R Z7424 u85 85),Z2859,Z2859⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4734 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z995 u24 24),(R (R Z5763 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2214 u44 44),Z6659,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3119,(R Z7768 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4992 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1382,Z5996,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6830 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z550 79),(R Z5164 u38 38),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6167,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2665,Z7095,Z2665,Z2665⟩,Z3524⟩,⟨⟨(R u79 Z743 79),(R Z5555 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1922,Z6456,Z1922,Z1922⟩,⟨(R u49 Z2929 49),Z7572,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3735⟩⟩,⟨⟨⟨Z141,(R (R Z4803 u36 36) u100 100),Z141,Z141⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5786 u36 36) u100 100),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2301,(R Z6703 u118 118),Z2301,Z2301⟩,Z3175⟩,⟨⟨(R u1 Z415 1),(R Z5023 u38 38),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,(R (R Z6042 u70 70) u85 85),Z1404,Z1404⟩,⟨(R u49 Z2514 49),(R (R Z6890 u70 70) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3318⟩,⟨⟨(R u108 Z601 108),(R Z5247 u84 84),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1655 u94 94),Z6282,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2707 49),(R Z7124 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3591⟩,⟨⟨(R u15 Z760 15),(R (R Z5616 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2024 u104 104),(R Z6510 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2988 u42 42),Z7604,(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5706,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2108 u42 42),Z6546,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3037 63),Z7675,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4874 u38 38),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1289,Z5828,Z1289,Z1289⟩,⟨Z2352,(R Z6737 u94 94),Z2352,Z2352⟩,(R (R Z3229 u94 94) u118 118)⟩,⟨⟨(R Z485 u42 42),Z5104,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1442 u84 84),(R (R Z6096 u70 70) u118 118),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2549 49),(R Z6979 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3412⟩,⟨⟨(R u79 Z660 79),Z5431,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1786 u36 36),(R (R Z6342 u85 85) u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2823 63),Z7333,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,(R Z5724 u38 38),Z961,Z961⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6588,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3095 u44 44),(R (R Z7703 u94 94) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4936 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1324,Z5968,Z1324,Z1324⟩,⟨(R u106 Z2386 106),Z6812,(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u127 Z3257 127)⟩,⟨⟨Z512,Z5144,Z512,Z512⟩,⟨Z1503,Z6132,Z1503,Z1503⟩,⟨(R u113 Z2622 113),(R Z7035 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3460⟩,⟨⟨Z710,(R Z5533 u38 38),Z710,Z710⟩,⟨(R Z1894 u38 38),Z6437,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2870,(R (R Z7434 u85 85) u94 94),Z2870,Z2870⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4749,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1129,(R (R Z5767 u36 36) u100 100),Z1129,Z1129⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6667 u118 118),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3128 63),Z7850,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u40 Z360 40),Z5008,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1392,Z6016,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6837 u94 94) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3274 63)⟩,⟨⟨Z565,Z5192,Z565,Z565⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6242,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2673 u36 36),(R Z7105 u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3553⟩,⟨⟨(R u79 Z747 79),Z5587,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1972 u70 70) u104 104),Z6480,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2943 113),(R Z7579 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3745⟩⟩,⟨⟨⟨Z162,(R Z4829 u38 38),Z162,Z162⟩,⟨Z1236,(R Z5792 u38 38),Z1236,Z1236⟩,⟨Z2318,Z6708,Z2318,Z2318⟩,Z3184⟩,⟨⟨(R u1 Z426 1),(R Z5027 u38 38),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1408,(R Z6054 u70 70),Z1408,Z1408⟩,⟨(R u49 Z2518 49),(R Z6928 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3323⟩,⟨⟨(R u108 Z609 108),(R Z5257 u84 84),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6292,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),(R Z7135 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3596⟩,⟨⟨(R u15 Z764 15),Z5642,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2029,(R Z6519 u94 94),Z2029,Z2029⟩,⟨Z2995,(R Z7628 u118 118),Z2995,Z2995⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 (R u82 Z908 82) 86),(R (R Z5711 u36 36) u100 100),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨Z2135,Z6556,Z2135,Z2135⟩,⟨(R u127 Z3056 127),Z7684,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4910,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1295,Z5890,Z1295,Z1295⟩,⟨(R (R Z2370 u38 38) u42 42),Z6747,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u106 Z492 106),Z5115,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1447,Z6106,Z1447,Z1447⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6988 u70 70) u94 94),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3418⟩,⟨⟨Z678,(R (R (R Z5464 u36 36) u38 38) u100 100),Z678,Z678⟩,⟨Z1808,(R Z6348 u85 85),Z1808,Z1808⟩,⟨(R u127 Z2834 127),(R Z7349 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4149 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R (R Z5753 u36 36) u38 38) u100 100),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u106 Z2182 106),Z6599,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3106,(R (R Z7728 u94 94) u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z320 15),(R Z4970 u38 38),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1337 u94 94),Z5980,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2390,(R Z6818 u94 94),Z2390,Z2390⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z519 15),(R (R Z5149 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1510,Z6148,Z1510,Z1510⟩,⟨(R u113 Z2633 113),(R Z7066 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3467⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z5545 u36 36) u100 100),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1901,(R Z6442 u118 118),Z1901,Z1901⟩,⟨(R u88 Z2903 88),(R (R Z7451 u85 85) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1153 u24 24),(R (R Z5778 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2275 108),Z6690,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R Z374 u24 24),(R (R Z5013 u36 36) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1396,(R Z6024 u118 118),Z1396,Z1396⟩,⟨(R u40 Z2468 40),Z6873,(R u40 Z2468 40),(R u40 Z2468 40)⟩,(R u127 Z3294 127)⟩,⟨⟨Z582,(R (R (R Z5225 u36 36) u84 84) u100 100),Z582,Z582⟩,⟨Z1606,(R Z6250 u94 94),Z1606,Z1606⟩,⟨(R Z2695 u84 84),Z7109,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3561⟩,⟨⟨(R u79 Z751 79),Z5606,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z6490,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2956 113),(R (R Z7586 u94 94) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3758⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4849 u36 36) u100 100),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1259,(R Z5803 u38 38),Z1259,Z1259⟩,⟨Z2329,(R Z6715 u70 70),Z2329,Z2329⟩,Z3190⟩,⟨⟨(R u65 Z452 65),Z5052,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,(R (R Z6060 u70 70) u94 94),Z1412,Z1412⟩,⟨(R u113 Z2526 113),(R (R Z6936 u70 70) u85 85),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3327⟩,⟨⟨(R u15 Z621 15),(R Z5267 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6304 u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2775 u22 22),(R Z7150 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3614⟩,⟨⟨(R u15 Z768 15),Z5660,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 Z2050 40),(R Z6524 u94 94),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u106 Z3003 106),(R Z7632 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,(R (R Z5715 u36 36) u100 100),Z922,Z922⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6563 u118 118),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3063 127),(R Z7688 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4920,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1304,Z5922,Z1304,Z1304⟩,⟨Z2377,(R Z6781 u85 85),Z2377,Z2377⟩,(R u127 Z3249 127)⟩,⟨⟨Z499,(R (R Z5128 u36 36) u100 100),Z499,Z499⟩,⟨Z1470,Z6118,Z1470,Z1470⟩,⟨(R u49 Z2596 49),(R (R Z6999 u70 70) u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3434⟩,⟨⟨Z686,(R (R Z5472 u36 36) u100 100),Z686,Z686⟩,⟨(R Z1813 u100 100),(R Z6407 u94 94),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2846 127),(R (R Z7412 u85 85) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3668⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4579 u36 36) u100 100),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z980,(R (R (R Z5758 u36 36) u38 38) u100 100),Z980,Z980⟩,⟨Z2204,Z6620,Z2204,Z2204⟩,⟨(R u108 Z3114 108),(R (R Z7732 u94 94) u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z335 79),Z4987,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1363,(R Z5987 u94 94),Z1363,Z1363⟩,⟨Z2394,Z6826,Z2394,Z2394⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z5155 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1519,Z6160,Z1519,Z1519⟩,⟨Z2645,(R Z7072 u85 85),Z2645,Z2645⟩,Z3512⟩,⟨⟨(R u15 Z730 15),(R (R Z5549 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1912,(R Z6450 u94 94),Z1912,Z1912⟩,⟨(R u49 Z2917 49),(R Z7487 u85 85),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4773 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5782 u36 36) u100 100),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u108 Z2287 108),(R Z6696 u118 118),(R u108 Z2287 108),(R u108 Z2287 108)⟩,(R u127 Z3163 127)⟩,⟨⟨Z406,(R (R Z5018 u36 36) u100 100),Z406,Z406⟩,⟨Z1400,(R Z6030 u70 70),Z1400,Z1400⟩,⟨(R Z2504 u104 104),(R Z6883 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z589 u44 44),(R (R (R Z5237 u36 36) u84 84) u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1628 u24 24),Z6260,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z7116 u118 118),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3577⟩,⟨⟨(R u79 Z755 79),(R (R Z5611 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1984 40),(R Z6495 u94 94),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2966,Z7594,Z2966,Z2966⟩,Z3763⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4860 u36 36) u100 100),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1265,(R Z5808 u38 38),Z1265,Z1265⟩,⟨Z2341,(R Z6721 u70 70),Z2341,Z2341⟩,Z3197⟩,⟨⟨Z462,(R Z5061 u84 84),Z462,Z462⟩,⟨Z1423,(R Z6068 u70 70),Z1423,Z1423⟩,⟨(R u113 Z2534 113),(R Z6961 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3359⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6311 u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7170 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3619⟩,⟨⟨(R u79 Z788 79),(R (R Z5668 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 (R Z2054 u38 38) 40),(R (R Z6528 u94 94) u118 118),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u106 Z3008 106),(R Z7640 u94 94),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3845,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z793 79),Z5686,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2104 u42 42),Z6536,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3025 63),Z7651,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z194,(R (R Z4867 u36 36) u100 100),Z194,Z194⟩,⟨(R Z1286 u81 81),(R Z5814 u38 38),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2347,(R Z6733 u85 85),Z2347,Z2347⟩,(R Z3226 u94 94)⟩,⟨⟨(R Z482 u42 42),Z5090,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1432,(R Z6092 u70 70),Z1432,Z1432⟩,⟨(R u49 Z2544 49),(R (R Z6971 u70 70) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3378⟩,⟨⟨(R u79 Z657 79),(R (R Z5277 u38 38) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1761 u100 100),(R Z6336 u85 85),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u63 Z2815 63),(R Z7330 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3637⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3880,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z940,(R Z5721 u38 38),Z940,Z940⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6572,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3086,(R Z7696 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4928 u38 38) u84 84),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1318,Z5958,Z1318,Z1318⟩,⟨Z2382,(R Z6792 u85 85),Z2382,Z2382⟩,(R u127 Z3254 127)⟩,⟨⟨(R u106 Z504 106),Z5137,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1496 u94 94),(R Z6128 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2608 49),(R (R Z7032 u70 70) u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3454⟩,⟨⟨Z694,(R (R Z5522 u36 36) u100 100),Z694,Z694⟩,⟨Z1885,Z6420,Z1885,Z1885⟩,⟨Z2860,(R Z7430 u85 85),Z2860,Z2860⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4740,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1045 u22 22),(R (R Z5764 u36 36) u100 100),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 Z2217 108),Z6660,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3125 63),(R Z7796 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z346 79),Z5001,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,Z6000,Z1388,Z1388⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6833 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z555 79),Z5166,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6168,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2668 u36 36),(R Z7096 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3536⟩,⟨⟨(R u79 Z744 79),(R Z5556 u38 38),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,Z6460,Z1923,Z1923⟩,⟨(R u49 Z2930 49),Z7575,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3737⟩⟩,⟨⟨⟨Z146,(R (R Z4816 u36 36) u100 100),Z146,Z146⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5787 u36 36) u100 100),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2302,(R Z6704 u118 118),Z2302,Z2302⟩,Z3177⟩,⟨⟨(R u1 Z420 1),(R Z5024 u38 38),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1405,(R (R Z6044 u70 70) u85 85),Z1405,Z1405⟩,⟨(R u49 Z2515 49),(R (R Z6899 u70 70) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3320⟩,⟨⟨Z605,(R (R (R Z5248 u36 36) u84 84) u100 100),Z605,Z605⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6286 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2712 49),(R Z7125 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3593⟩,⟨⟨(R u15 Z761 15),(R Z5621 u38 38),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2025 u104 104),(R Z6511 u94 94),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2989 u42 42),Z7619,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5707,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2110 106),Z6547,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3045 127),(R Z7676 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4875 u38 38),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1291,Z5853,Z1291,Z1291⟩,⟨Z2358,Z6744,Z2358,Z2358⟩,(R u63 Z3233 63)⟩,⟨⟨Z488,(R (R Z5105 u36 36) u100 100),Z488,Z488⟩,⟨(R Z1444 u84 84),(R Z6098 u70 70),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2569 113),(R (R Z6980 u70 70) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3413⟩,⟨⟨Z669,Z5443,Z669,Z669⟩,⟨(R Z1787 u36 36),(R (R Z6344 u85 85) u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2824 63),Z7340,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z963,Z5749,Z963,Z963⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6592,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3096 u44 44),(R Z7720 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z315 15),Z4966,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u82 Z1328 82),(R Z5970 u85 85),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u106 Z2387 106),Z6815,(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z513 15),Z5145,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1504,Z6136,Z1504,Z1504⟩,⟨(R u113 Z2623 113),(R (R Z7036 u70 70) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3462⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5541,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1896 u38 38),Z6438,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u40 Z2871 40),(R (R Z7440 u85 85) u94 94),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4756,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1141,(R (R Z5774 u36 36) u100 100),Z1141,Z1141⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6668 u118 118),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3138 63),(R Z7852 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z364,Z5010,Z364,Z364⟩,⟨Z1393,Z6018,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6838 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨Z567,(R Z5210 u84 84),Z567,Z567⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6244,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2678,Z7106,Z2678,Z2678⟩,Z3557⟩,⟨⟨(R u79 Z748 79),Z5597,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z6482,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2946 113),(R Z7582 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3746⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4837,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1242,(R Z5794 u38 38),Z1242,Z1242⟩,⟨Z2319,(R Z6711 u118 118),Z2319,Z2319⟩,Z3185⟩,⟨⟨(R u65 Z440 65),(R Z5028 u38 38),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,(R Z6056 u70 70),Z1409,Z1409⟩,⟨(R u49 Z2520 49),(R Z6929 u70 70),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3324⟩,⟨⟨(R u108 Z611 108),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6298 u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),Z7136,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3602⟩,⟨⟨(R u15 Z765 15),(R (R Z5653 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 Z2038 40),(R Z6520 u94 94),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u106 Z2997 106),Z7629,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z910 82),(R (R Z5712 u36 36) u100 100),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6559,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3057 127),(R Z7685 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4911 u36 36) u100 100),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1298,Z5914,Z1298,Z1298⟩,⟨(R (R Z2374 u38 38) u42 42),Z6767,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u106 Z495 106),(R (R Z5117 u36 36) u100 100),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1452,Z6108,Z1452,Z1452⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6989 u70 70) u94 94),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3420⟩,⟨⟨Z682,(R (R Z5465 u36 36) u100 100),Z682,Z682⟩,⟨Z1809,Z6402,Z1809,Z1809⟩,⟨(R u127 Z2837 127),(R Z7350 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4151 u36 36) u100 100),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R (R Z5755 u36 36) u38 38) u100 100),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u106 Z2187 106),Z6600,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u108 Z3107 108),(R Z7729 u94 94),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z328 79),Z4980,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,Z5982,Z1341,Z1341⟩,⟨(R u106 Z2391 106),Z6819,(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z524 15),(R (R Z5152 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1512,Z6156,Z1512,Z1512⟩,⟨(R u113 Z2634 113),Z7067,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3498⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5546 u36 36) u100 100),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1905,(R Z6444 u118 118),Z1905,Z1905⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7452 u85 85),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4764,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1154 u24 24),(R (R Z5779 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6691,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u88 Z385 88),(R (R Z5015 u36 36) u100 100),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1397,Z6026,Z1397,Z1397⟩,⟨(R u40 Z2469 40),(R Z6879 u118 118),(R u40 Z2469 40),(R u40 Z2469 40)⟩,(R u127 Z3295 127)⟩,⟨⟨Z586,(R (R Z5226 u38 38) u84 84),Z586,Z586⟩,⟨Z1618,(R Z6252 u94 94),Z1618,Z1618⟩,⟨(R (R Z2696 u84 84) u100 100),Z7112,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3566⟩,⟨⟨(R u79 Z752 79),Z5607,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1977,Z6492,Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R Z7587 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3759⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4850 u38 38),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1260,(R Z5805 u38 38),Z1260,Z1260⟩,⟨Z2330,(R Z6718 u70 70),Z2330,Z2330⟩,Z3194⟩,⟨⟨Z455,Z5053,Z455,Z455⟩,⟨Z1413,(R Z6062 u70 70),Z1413,Z1413⟩,⟨(R u113 Z2527 113),(R (R Z6943 u70 70) u85 85),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3352⟩,⟨⟨(R u15 Z622 15),(R (R (R (R Z5268 u36 36) u38 38) u84 84) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1712,(R (R Z6306 u85 85) u94 94),Z1712,Z1712⟩,⟨(R (R Z2776 u22 22) u38 38),Z7151,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3615⟩,⟨⟨(R u79 Z785 79),Z5662,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R (R Z6525 u94 94) u118 118),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z3004,(R Z7633 u94 94),Z3004,Z3004⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,(R (R Z5716 u36 36) u100 100),Z924,Z924⟩,⟨(R u106 Z2167 106),(R Z6564 u118 118),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3071,(R Z7691 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R Z269 u38 38),(R Z4923 u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1307,Z5931,Z1307,Z1307⟩,⟨Z2378,(R (R Z6782 u85 85) u94 94),Z2378,Z2378⟩,(R u127 Z3250 127)⟩,⟨⟨(R u106 Z500 106),(R Z5129 u38 38),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1471,Z6120,Z1471,Z1471⟩,⟨(R u49 Z2597 49),(R Z7000 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3437⟩,⟨⟨Z688,(R Z5477 u38 38),Z688,Z688⟩,⟨(R Z1814 u100 100),(R Z6408 u94 94),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2849 127),(R Z7413 u85 85),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3670⟩⟩,⟨⟨⟨Z88,(R (R Z4585 u36 36) u100 100),Z88,Z88⟩,⟨Z990,(R (R (R Z5759 u36 36) u38 38) u100 100),Z990,Z990⟩,⟨(R Z2210 u44 44),(R Z6623 u118 118),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3115,(R Z7739 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z340 79),Z4989,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1364,(R Z5988 u94 94),Z1364,Z1364⟩,⟨Z2398,(R Z6827 u118 118),Z2398,Z2398⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z539 79),(R (R Z5156 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1525 u22 22),(R Z6163 u118 118),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2647,(R Z7078 u85 85),Z2647,Z2647⟩,Z3517⟩,⟨⟨(R u15 Z731 15),(R (R Z5550 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1918,(R Z6452 u94 94),Z1918,Z1918⟩,⟨(R u49 Z2920 49),(R (R Z7488 u85 85) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5783 u36 36) u100 100),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6699,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z408 1),(R (R Z5019 u36 36) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1401,(R Z6032 u70 70),Z1401,Z1401⟩,⟨(R u49 Z2509 49),(R (R Z6886 u70 70) u85 85),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3299 127)⟩,⟨⟨(R Z590 u44 44),(R (R Z5238 u38 38) u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1629,Z6264,Z1629,Z1629⟩,⟨Z2700,Z7117,Z2700,Z2700⟩,Z3578⟩,⟨⟨(R u79 Z757 79),(R (R Z5613 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2003,(R Z6496 u94 94),Z2003,Z2003⟩,⟨Z2978,(R Z7595 u118 118),Z2978,Z2978⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4863 u36 36) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1268,(R Z5810 u38 38),Z1268,Z1268⟩,⟨Z2342,(R Z6727 u70 70),Z2342,Z2342⟩,Z3200⟩,⟨⟨Z470,(R Z5062 u84 84),Z470,Z470⟩,⟨Z1424,(R Z6078 u70 70),Z1424,Z1424⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6967 u70 70),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3372⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6312 u85 85),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2806,Z7171,Z2806,Z2806⟩,Z3620⟩,⟨⟨(R u79 Z789 79),(R (R Z5669 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R Z6530 u94 94),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨Z3009,(R (R Z7641 u94 94) u118 118),Z3009,Z3009⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3847,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z794 79),Z5701,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2105 u42 42),Z6539,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3030 63),(R Z7658 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4868 u38 38),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1287 u81 81),(R Z5815 u38 38),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2348,Z6735,Z2348,Z2348⟩,(R (R Z3227 u94 94) u118 118)⟩,⟨⟨(R Z483 u42 42),(R (R Z5092 u36 36) u100 100),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1439,(R (R Z6094 u70 70) u118 118),Z1439,Z1439⟩,⟨(R u49 Z2546 49),(R Z6972 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3380⟩,⟨⟨(R u79 Z658 79),(R (R Z5281 u38 38) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,(R Z6338 u85 85),Z1765,Z1765⟩,⟨(R u63 Z2820 63),Z7331,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,(R Z5722 u38 38),Z941,Z941⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6579,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3089,(R Z7701 u94 94),Z3089,Z3089⟩⟩,⟨⟨Z300,(R Z4934 u84 84),Z300,Z300⟩,⟨(R u82 Z1322 82),Z5960,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2383,(R Z6807 u94 94),Z2383,Z2383⟩,(R u127 Z3255 127)⟩,⟨⟨(R u106 Z505 106),(R (R Z5138 u36 36) u100 100),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R (R Z1497 u85 85) u94 94),Z6130,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u49 Z2610 49),(R Z7033 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3456⟩,⟨⟨Z695,Z5531,Z695,Z695⟩,⟨(R Z1892 u38 38),Z6428,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u40 Z2862 40),(R Z7431 u85 85),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4741 u36 36) u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1046 u22 22),(R (R Z5765 u36 36) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2224 108),Z6663,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3126 63),(R Z7817 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z353,(R (R Z5002 u36 36) u100 100),Z353,Z353⟩,⟨Z1389,Z6006,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6835 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z557 79),Z5189,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6234 u85 85),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2670 u36 36),Z7097,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3540⟩,⟨⟨(R u79 Z745 79),(R Z5558 u38 38),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1955,Z6464,Z1955,Z1955⟩,⟨(R u49 Z2932 49),Z7577,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3739⟩⟩,⟨⟨⟨Z149,Z4822,Z149,Z149⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5788 u36 36) u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2303,Z6706,Z2303,Z2303⟩,Z3182⟩,⟨⟨(R u1 Z421 1),(R Z5025 u38 38),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1406,(R Z6050 u70 70),Z1406,Z1406⟩,⟨(R u49 Z2516 49),(R Z6900 u70 70),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3321⟩,⟨⟨(R u108 Z606 108),(R (R Z5249 u38 38) u84 84),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6288 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2717 49),(R (R Z7126 u94 94) u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3594⟩,⟨⟨(R u15 Z762 15),(R Z5623 u38 38),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2027 u104 104),(R Z6512 u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2990 u42 42),Z7620,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5708 u36 36) u38 38) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2115 106),Z6548,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3049 127),Z7682,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4904 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1292,Z5882,Z1292,Z1292⟩,⟨Z2364,Z6745,Z2364,Z2364⟩,(R u63 Z3235 63)⟩,⟨⟨(R u106 Z489 106),(R Z5106 u38 38),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1445 u84 84),(R Z6099 u70 70),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2570 113),(R (R Z6982 u70 70) u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3415⟩,⟨⟨Z671,Z5453,Z671,Z671⟩,⟨(R Z1788 u36 36),(R Z6346 u85 85),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2826 63),(R Z7341 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z964 u81 81) u84 84),Z5751,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u106 Z2179 106),(R Z6595 u118 118),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3097 u44 44),(R (R Z7721 u94 94) u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z317 15),Z4968,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u82 Z1329 82),(R Z5972 u85 85),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2388,(R Z6816 u118 118),Z2388,Z2388⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z517 15),Z5147,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1506,Z6140,Z1506,Z1506⟩,⟨(R u113 Z2624 113),(R Z7057 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3463⟩,⟨⟨(R Z719 u70 70),(R (R (R Z5542 u36 36) u38 38) u100 100),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1899,Z6440,Z1899,Z1899⟩,⟨(R Z2881 u24 24),(R (R Z7441 u85 85) u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4757,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1142,(R (R Z5775 u36 36) u100 100),Z1142,Z1142⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6671,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u40 Z366 40),Z5011,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1394,Z6020,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6846 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨Z576,(R Z5222 u84 84),Z576,Z576⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6246,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2684,(R Z7107 u94 94),Z2684,Z2684⟩,Z3559⟩,⟨⟨(R u79 Z749 79),(R (R Z5598 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6486 u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2947 113),(R Z7584 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3747⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4839 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1256,(R Z5795 u38 38),Z1256,Z1256⟩,⟨Z2326,(R Z6712 u118 118),Z2326,Z2326⟩,Z3188⟩,⟨⟨(R u65 Z446 65),Z5047,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R (R Z6058 u70 70) u94 94),Z1410,Z1410⟩,⟨(R u49 Z2524 49),(R Z6931 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩,⟨⟨Z612,(R (R Z5259 u38 38) u84 84),Z612,Z612⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6300 u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7143 u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3604⟩,⟨⟨(R u15 Z766 15),(R Z5654 u38 38),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z2039 40),(R Z6521 u94 94),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2998,(R Z7630 u118 118),Z2998,Z2998⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R Z5713 u36 36) u100 100),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6560,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3061 127),Z7686,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z249,Z4916,Z249,Z249⟩,⟨Z1300,Z5915,Z1300,Z1300⟩,⟨(R u106 Z2375 106),(R Z6768 u94 94),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u63 Z3247 63)⟩,⟨⟨Z497,Z5126,Z497,Z497⟩,⟨Z1464,(R Z6110 u85 85),Z1464,Z1464⟩,⟨Z2594,(R (R (R Z6990 u70 70) u94 94) u118 118),Z2594,Z2594⟩,Z3432⟩,⟨⟨Z683,(R (R Z5469 u36 36) u100 100),Z683,Z683⟩,⟨Z1810,Z6404,Z1810,Z1810⟩,⟨(R u127 Z2840 127),(R (R Z7351 u94 94) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4556 u36 36) u38 38) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z978,(R (R (R Z5756 u36 36) u38 38) u100 100),Z978,Z978⟩,⟨Z2189,Z6608,Z2189,Z2189⟩,⟨(R u108 Z3111 108),(R (R Z7730 u94 94) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4981 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1343,(R Z5985 u94 94),Z1343,Z1343⟩,⟨(R u106 Z2392 106),Z6823,(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3264⟩,⟨⟨(R u15 Z525 15),(R (R Z5153 u36 36) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1513,Z6158,Z1513,Z1513⟩,⟨(R u113 Z2635 113),(R Z7070 u85 85),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3500⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z5547 u36 36) u100 100),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1906,Z6447,Z1906,Z1906⟩,⟨Z2912,(R Z7467 u85 85),Z2912,Z2912⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4771 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1162 88),(R (R Z5780 u36 36) u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6692,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u88 Z396 88),(R (R Z5016 u36 36) u100 100),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1398,Z6027,Z1398,Z1398⟩,⟨(R Z2477 u44 44),(R Z6881 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z587 u44 44),(R Z5235 u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1619,Z6254,Z1619,Z1619⟩,⟨(R (R Z2697 u84 84) u100 100),Z7114,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3572⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5608 u36 36) u38 38) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1978 40),(R Z6493 u94 94),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2961,Z7591,Z2961,Z2961⟩,Z3760⟩⟩,⟨⟨⟨Z172,Z4855,Z172,Z172⟩,⟨Z1262,(R Z5806 u38 38),Z1262,Z1262⟩,⟨Z2338,(R Z6719 u70 70),Z2338,Z2338⟩,Z3195⟩,⟨⟨Z459,Z5056,Z459,Z459⟩,⟨Z1414,(R Z6063 u70 70),Z1414,Z1414⟩,⟨(R u113 Z2530 113),(R (R Z6945 u70 70) u85 85),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3353⟩,⟨⟨(R u15 Z633 15),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z6308 u85 85) u94 94),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7168 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3616⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5663 u36 36) u38 38) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R Z6526 u94 94) u118 118),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨Z3006,(R Z7634 u94 94),Z3006,Z3006⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z925,(R Z5717 u38 38),Z925,Z925⟩,⟨(R u106 Z2168 106),Z6566,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3073,(R Z7693 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4924 u84 84),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1309 u18 18),Z5942,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u106 Z2379 106),(R Z6783 u85 85),(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u106 Z501 106),Z5134,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1492,Z6122,Z1492,Z1492⟩,⟨(R u49 Z2598 49),(R Z7008 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3439⟩,⟨⟨Z689,Z5509,Z689,Z689⟩,⟨(R Z1815 u100 100),Z6410,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2852 127),(R Z7422 u85 85),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4587 u36 36) u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R (R Z5760 u36 36) u38 38) u100 100),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R Z2211 u44 44),(R Z6624 u118 118),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3116 108),(R Z7766 u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z341 79),Z4990,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1366,Z5991,Z1366,Z1366⟩,⟨Z2401,Z6828,Z2401,Z2401⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z543 79),(R Z5160 u38 38),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1526 u22 22),(R Z6164 u118 118),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2654,(R (R Z7080 u85 85) u118 118),Z2654,Z2654⟩,Z3521⟩,⟨⟨(R u15 Z741 15),(R Z5553 u38 38),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1919,Z6454,Z1919,Z1919⟩,⟨(R u49 Z2921 49),(R Z7567 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4775 u38 38) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5784 u36 36) u100 100),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2295,Z6700,Z2295,Z2295⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z411 1),(R (R Z5020 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1402,(R Z6038 u70 70),Z1402,Z1402⟩,⟨(R u49 Z2510 49),(R Z6888 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z591 u44 44),(R Z5245 u84 84),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1630 u24 24),Z6272,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2701 49),(R Z7118 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3579⟩,⟨⟨Z758,(R (R Z5614 u36 36) u100 100),Z758,Z758⟩,⟨Z2015,(R Z6500 u94 94),Z2015,Z2015⟩,⟨(R Z2986 u42 42),Z7596,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3767⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4864 u36 36) u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1282 u81 81),(R Z5811 u38 38),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2343,(R Z6728 u70 70),Z2343,Z2343⟩,Z3201⟩,⟨⟨Z471,(R (R (R Z5063 u36 36) u84 84) u100 100),Z471,Z471⟩,⟨Z1426,(R Z6080 u70 70),Z1426,Z1426⟩,⟨Z2541,(R Z6968 u70 70),Z2541,Z2541⟩,Z3373⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6316 u85 85),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z2808 63),(R Z7172 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3632⟩,⟨⟨(R u79 Z790 79),(R (R Z5671 u36 36) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2083,(R Z6531 u94 94),Z2083,Z2083⟩,⟨(R u106 Z3010 106),(R Z7642 u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3848,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z810,Z5704,Z810,Z810⟩,⟨(R Z2107 u42 42),Z6540,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3036 63),(R Z7665 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4872 u38 38),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1288,Z5824,Z1288,Z1288⟩,⟨Z2351,Z6736,Z2351,Z2351⟩,(R (R Z3228 u94 94) u118 118)⟩,⟨⟨(R Z484 u42 42),Z5103,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1441 u84 84),(R (R Z6095 u70 70) u118 118),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u49 Z2547 49),(R Z6978 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3397⟩,⟨⟨(R u79 Z659 79),(R (R Z5283 u38 38) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1785,(R Z6340 u85 85),Z1785,Z1785⟩,⟨(R u63 Z2821 63),(R Z7332 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,(R Z5723 u38 38),Z960,Z960⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6580,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z3094 u44 44),(R Z7702 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4935 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u82 Z1323 82),Z5966,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u106 Z2385 106),Z6808,(R u106 Z2385 106),(R u106 Z2385 106)⟩,(R u127 Z3256 127)⟩,⟨⟨Z506,(R Z5139 u38 38),Z506,Z506⟩,⟨Z1501,Z6131,Z1501,Z1501⟩,⟨(R u113 Z2621 113),(R (R Z7034 u70 70) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3458⟩,⟨⟨Z704,(R (R Z5532 u36 36) u100 100),Z704,Z704⟩,⟨(R Z1893 u38 38),Z6436,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u40 Z2865 40),(R (R Z7432 u85 85) u118 118),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4747,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1048 u22 22),(R (R Z5766 u36 36) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2241,Z6664,Z2241,Z2241⟩,⟨(R u63 Z3127 63),(R Z7849 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u40 Z357 40),(R Z5003 u38 38),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1390,Z6008,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6836 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3273 63)⟩,⟨⟨Z562,Z5191,Z562,Z562⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6236 u85 85),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2671 u36 36),Z7101,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3543⟩,⟨⟨(R u79 Z746 79),Z5562,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6472,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2940 113),(R Z7578 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3741⟩⟩,⟨⟨⟨Z158,(R (R Z4828 u36 36) u100 100),Z158,Z158⟩,⟨Z1235,(R Z5791 u38 38),Z1235,Z1235⟩,⟨Z2314,Z6707,Z2314,Z2314⟩,Z3183⟩,⟨⟨(R u1 Z423 1),(R Z5026 u38 38),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1407,(R Z6052 u70 70),Z1407,Z1407⟩,⟨(R u49 Z2517 49),(R Z6920 u70 70),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3322⟩,⟨⟨(R u108 Z607 108),(R Z5254 u84 84),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6290,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),(R Z7127 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3595⟩,⟨⟨(R u15 Z763 15),Z5639,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2028 u104 104),(R Z6518 u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2991 u42 42),(R Z7621 u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 (R u82 Z907 82) 86),(R (R Z5709 u36 36) u100 100),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R u106 Z2116 106),Z6555,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3051 127),(R Z7683 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4909,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1294,Z5883,Z1294,Z1294⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6746 u118 118),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u63 Z3237 63)⟩,⟨⟨Z491,Z5114,Z491,Z491⟩,⟨(R Z1446 u84 84),(R Z6100 u70 70),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z6986 u70 70) u94 94),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3417⟩,⟨⟨Z676,(R (R Z5454 u36 36) u100 100),Z676,Z676⟩,⟨(R Z1789 u36 36),(R Z6347 u85 85),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2829,(R Z7343 u94 94),Z2829,Z2829⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4055 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z5752,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u106 Z2180 106),(R Z6596 u118 118),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u108 Z3105 108),(R Z7727 u94 94),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4969 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u82 Z1334 82),Z5978,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2389,Z6817,Z2389,Z2389⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5148 u36 36) u38 38) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1507,Z6147,Z1507,Z1507⟩,⟨(R u113 Z2632 113),Z7064,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3465⟩,⟨⟨(R Z720 u94 94),(R (R Z5543 u36 36) u100 100),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1900,(R Z6441 u118 118),Z1900,Z1900⟩,⟨(R u88 Z2892 88),(R (R Z7443 u85 85) u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4758 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,(R (R Z5776 u36 36) u100 100),Z1148,Z1148⟩,⟨(R u108 Z2274 108),Z6672,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u40 Z368 40),(R (R (R Z5012 u36 36) u38 38) u100 100),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1395,(R Z6022 u118 118),Z1395,Z1395⟩,⟨Z2454,Z6847,Z2454,Z2454⟩,(R u127 Z3293 127)⟩,⟨⟨Z579,(R Z5224 u84 84),Z579,Z579⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6248,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2694 u100 100),Z7108,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3560⟩,⟨⟨(R u79 Z750 79),(R Z5599 u38 38),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z6488 u118 118),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u113 Z2953 113),(R Z7585 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3756⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4840 u38 38),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1257,(R Z5802 u38 38),Z1257,Z1257⟩,⟨Z2327,(R Z6713 u70 70),Z2327,Z2327⟩,Z3189⟩,⟨⟨(R u65 Z449 65),Z5050,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1411,(R (R Z6059 u70 70) u94 94),Z1411,Z1411⟩,⟨(R u113 Z2525 113),(R (R (R Z6935 u70 70) u85 85) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3326⟩,⟨⟨Z618,(R Z5266 u84 84),Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6302 u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2774 u38 38),Z7144,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3613⟩,⟨⟨(R u15 Z767 15),Z5659,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 Z2040 40),(R Z6522 u94 94),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u106 Z3001 106),Z7631,(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R (R Z5714 u36 36) u100 100),Z917,Z917⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6562 u118 118),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3062 127),(R Z7687 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z258,Z4917,Z258,Z258⟩,⟨Z1301,Z5918,Z1301,Z1301⟩,⟨Z2376,(R Z6780 u85 85),Z2376,Z2376⟩,(R u127 Z3248 127)⟩,⟨⟨(R u106 Z498 106),Z5127,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1465,(R Z6112 u85 85),Z1465,Z1465⟩,⟨(R u49 Z2595 49),(R (R Z6991 u70 70) u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3433⟩,⟨⟨Z684,(R (R Z5470 u36 36) u100 100),Z684,Z684⟩,⟨(R Z1812 u100 100),(R Z6405 u94 94),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2841 127),(R Z7368 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3666⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4577 u36 36) u100 100),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z979,(R (R (R Z5757 u36 36) u38 38) u100 100),Z979,Z979⟩,⟨Z2203,Z6619,Z2203,Z2203⟩,⟨(R u108 Z3113 108),(R Z7731 u94 94),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4982 u38 38),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1355,(R Z5986 u94 94),Z1355,Z1355⟩,⟨(R u106 Z2393 106),Z6825,(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z530 15),(R (R Z5154 u36 36) u100 100),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1516,Z6159,Z1516,Z1516⟩,⟨(R u113 Z2636 113),(R (R Z7071 u85 85) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3510⟩,⟨⟨(R u15 Z727 15),(R (R Z5548 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1911,Z6448,Z1911,Z1911⟩,⟨(R u49 Z2914 49),(R (R Z7486 u85 85) u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4772 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1181 u85 85),(R (R Z5781 u36 36) u100 100),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6695 u118 118),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z5017 u36 36) u100 100),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1399,Z6028,Z1399,Z1399⟩,⟨(R u108 Z2492 108),Z6882,(R u108 Z2492 108),(R u108 Z2492 108)⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z588 u44 44),(R Z5236 u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1627 u24 24),Z6256,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2698 u84 84) u100 100),Z7115,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3575⟩,⟨⟨(R u79 Z754 79),(R (R Z5609 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1983 40),(R Z6494 u94 94),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2965,Z7593,Z2965,Z2965⟩,Z3762⟩⟩,⟨⟨⟨Z178,(R (R (R Z4859 u36 36) u38 38) u100 100),Z178,Z178⟩,⟨Z1264,(R Z5807 u38 38),Z1264,Z1264⟩,⟨Z2339,(R (R Z6720 u70 70) u94 94),Z2339,Z2339⟩,Z3196⟩,⟨⟨Z460,(R Z5060 u84 84),Z460,Z460⟩,⟨Z1421,(R Z6064 u70 70),Z1421,Z1421⟩,⟨(R u113 Z2531 113),(R (R Z6960 u70 70) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3357⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z6310 u85 85),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7169,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3618⟩,⟨⟨(R u79 Z787 79),(R (R Z5664 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z6527 u94 94) u118 118),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u106 Z3007 106),(R Z7639 u94 94),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R Z5719 u38 38),Z926,Z926⟩,⟨(R u106 Z2170 106),Z6567,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3080,(R Z7694 u94 94),Z3080,Z3080⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4926 u84 84),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u82 Z1316 82),Z5951,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u106 Z2380 106),(R Z6790 u85 85),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 Z3252 127)⟩,⟨⟨Z502,Z5135,Z502,Z502⟩,⟨(R (R Z1494 u85 85) u94 94),Z6124,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2606 49),(R Z7015 u70 70),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3451⟩,⟨⟨Z690,Z5510,Z690,Z690⟩,⟨Z1817,Z6412,Z1817,Z1817⟩,⟨Z2855,(R (R Z7423 u85 85) u94 94),Z2855,Z2855⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4733,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z5762 u36 36) u100 100),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R Z2212 u44 44),Z6628,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3117 108),Z7767,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z343 79),Z4991,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1369,Z5992,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6829 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z544 79),(R Z5161 u38 38),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1553,Z6166,Z1553,Z1553⟩,⟨Z2656,(R Z7081 u85 85),Z2656,Z2656⟩,Z3522⟩,⟨⟨(R u79 Z742 79),(R Z5554 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1920,Z6455,Z1920,Z1920⟩,⟨(R u49 Z2927 49),Z7568,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3733⟩⟩,⟨⟨⟨Z139,(R Z4780 u84 84),Z139,Z139⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5785 u36 36) u100 100),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2300,(R Z6702 u118 118),Z2300,Z2300⟩,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z414 1),(R Z5021 u38 38),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1403,(R Z6040 u70 70),Z1403,Z1403⟩,⟨(R u49 Z2511 49),(R Z6889 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3317⟩,⟨⟨(R u108 Z600 108),(R Z5246 u84 84),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1631 u24 24),Z6280,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2706 49),(R Z7119 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3589⟩,⟨⟨(R u15 Z759 15),(R (R Z5615 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2016,(R Z6504 u94 94),Z2016,Z2016⟩,⟨Z2987,(R Z7603 u118 118),Z2987,Z2987⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4865 u36 36) u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1283 u81 81),(R Z5812 u38 38),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2344,(R (R Z6729 u70 70) u118 118),Z2344,Z2344⟩,(R Z3224 u118 118)⟩,⟨⟨Z476,(R Z5069 u84 84),Z476,Z476⟩,⟨Z1427,(R Z6088 u70 70),Z1427,Z1427⟩,⟨(R u49 Z2542 49),(R (R Z6969 u70 70) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3375⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 Z1755 106),(R Z6320 u85 85),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u63 Z2811 63),(R Z7295 u85 85),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3633⟩,⟨⟨(R u79 Z791 79),(R Z5676 u38 38),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2095,(R Z6532 u94 94),Z2095,Z2095⟩,⟨Z3013,Z7649,Z3013,Z3013⟩,Z3842⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25971 ok25971)
