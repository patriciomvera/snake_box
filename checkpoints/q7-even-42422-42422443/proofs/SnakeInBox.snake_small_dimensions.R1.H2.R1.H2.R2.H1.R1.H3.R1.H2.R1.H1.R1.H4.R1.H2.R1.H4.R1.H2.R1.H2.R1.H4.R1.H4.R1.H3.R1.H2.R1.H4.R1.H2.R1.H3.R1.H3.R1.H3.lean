import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s29681 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 134148204068956) (lf 57349)) (node (lf 1581217) (lf 1116992773615435804) (lf 1581217) (lf 1581217)) (node (lf 59928551710789) (lf 882810539720867852) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662515) (lf 882782497342423052) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944059559947) (lf 16644595756) (lf 15944059559947) (lf 15944059559947)) (node (lf 133602945179827) (lf 1135017065582231596) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443449541) (lf 882803389875388466) (lf 16443449541) (lf 16443449541)) (node (lf 16846119099) (lf 8707709960891962720276) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182836929063844724740) (lf 6715425569931664982032) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35738222026805) (lf 1135043457619820596) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718491165) (lf 1062960575552520266) (lf 68725718491165) (lf 68725718491165)) (node (lf 3318163) (lf 97863514652722) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 1116991673835356184) (lf 12550627475) (lf 12550627475)) (node (lf 11953832472922519257092) (lf 8855401035659521736776) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906726059) (lf 97862709297160) (lf 15906726059) (lf 15906726059)) (node (lf 3178809) (lf 7748515319844572790844) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597575) (lf 3539313) (lf 1597575) (lf 1597575)) (node (lf 58827026571307) (lf 8855337961075482624028) (lf 58827026571307) (lf 58827026571307)) (node (lf 15906480269) (lf 105013292875796) (lf 15906480269) (lf 15906480269)) (node (lf 136905641320629) (lf 7305793435686459179020) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 918813498284261508) (lf 927851487487967304) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987412501) (lf 6863008546213539004462) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415315) (lf 6376095800) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664527037) (lf 81370840530964) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12147990677) (lf 7527172381168909221904) (lf 12147990677) (lf 12147990677)) (node (lf 33538661785629) (lf 1117024661197946934) (lf 33538661785629) (lf 33538661785629)) (node (lf 942187) (lf 1062968272133914712) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 9002956961756329164850) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736230924) (lf 9298023787849274884120) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217785703672605851654) (lf 1135043459230433356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68726792233005) (lf 972880879511109640) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227973) (lf 8707836083671761879100) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1613957) (lf 3539327) (lf 1613957) (lf 1613957)) (node (lf 1351112876580225036) (lf 819750793317302316) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 13893214353) (lf 81370236551188) (lf 13893214353) (lf 13893214353)) (node (lf 16712130803) (lf 8707836057283482812428) (lf 16712130803) (lf 16712130803))) (node (node (lf 9346855575561) (lf 136354073174106) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 7084369478396991160372) (lf 1499191) (lf 1499191)) (node (lf 189121973256216) (lf 103361073111100) (lf 189121973256216) (lf 189121973256216)) (node (lf 2105591) (lf 945859281344233510) (lf 2105591) (lf 2105591))) (node (node (lf 14429905047) (lf 6641530511643681980440) (lf 14429905047) (lf 14429905047)) (node (lf 1135012671898730652) (lf 1135043458022473786) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315726437) (lf 765688905285599240) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 909834881834975288) (lf 3490077) (lf 3490077))) (node (node (lf 221207) (lf 1117024659184680984) (lf 221207) (lf 221207)) (node (lf 48933166964745) (lf 81370235961352) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449731119) (lf 111056849027080) (lf 7449731119) (lf 7449731119)) (node (lf 3359055) (lf 972885277826285636) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1138699) (lf 918841536568459288) (lf 1138699) (lf 1138699)) (node (lf 16174669969) (lf 1135007169977434156) (lf 16174669969) (lf 16174669969)) (node (lf 63228026183699) (lf 134153237332006) (lf 63228026183699) (lf 63228026183699)) (node (lf 140754200477912) (lf 882786895388934164) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 3422773267) (lf 7084252365015470014480) (lf 3422773267) (lf 3422773267)) (node (lf 1531963) (lf 7600959377255090946100) (lf 1531963) (lf 1531963)) (node (lf 136903761928345) (lf 1062957271447494724) (lf 136903761928345) (lf 136903761928345)) (node (lf 17249050817) (lf 93465468141610) (lf 17249050817) (lf 17249050817))) (node (node (lf 119307817394325) (lf 927825091356885016) (lf 119307817394325) (lf 119307817394325)) (node (lf 11806492703664705568800) (lf 1117010368217661504) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 81370839941128) (lf 16040911047) (lf 16040911047)) (node (lf 3375405) (lf 972892974139195448) (lf 3375405) (lf 3375405))) (node (node (lf 1564815) (lf 7527055294175667142684) (lf 1564815) (lf 1564815)) (node (lf 99739700883462732043010058) (lf 118753631862792) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200706664) (lf 76969572352012) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3293529) (lf 8707836089169320017990) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 90119) (lf 3342697) (lf 90119) (lf 90119)) (node (lf 1482885) (lf 7527109337371195686940) (lf 1482885) (lf 1482885)) (node (lf 59928551710733) (lf 945860934504169484) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315699) (lf 972854491232010252) (lf 16846315699) (lf 16846315699))) (node (node (lf 42334217707533) (lf 900818886352863267) (lf 42334217707533) (lf 42334217707533)) (node (lf 133603213631667) (lf 1135019264605519916) (lf 133603213631667) (lf 133603213631667)) (node (lf 134154915823812) (lf 105015306682418) (lf 134154915823812) (lf 134154915823812)) (node (lf 68727329366077) (lf 8707745989688981749780) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 99516071190675) (lf 7600869285471334072336) (lf 99516071190675) (lf 99516071190675)) (node (lf 33539064504365) (lf 1116998272918487094) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839492372788972978204) (lf 972892974609006674) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3211529) (lf 7748479285549995622450) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 1116992773347000344) (lf 14698373275) (lf 14698373275)) (node (lf 13758963909) (lf 9298140907827865796680) (lf 13758963909) (lf 13758963909)) (node (lf 16846250155) (lf 108856349229064) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 8707746011679214305340) (lf 3359035) (lf 3359035)))) (node (node (node (lf 873778601320824964) (lf 3277173) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 102816082649227) (lf 7896125283639350624284) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920488879339945998) (lf 81368088772628) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980582645) (lf 882782499758440460) (lf 16980582645) (lf 16980582645))) (node (node (lf 1171471) (lf 1135017070347386952) (lf 1171471) (lf 1171471)) (node (lf 64325524299797) (lf 7379535394676855488558) (lf 64325524299797) (lf 64325524299797)) (node (lf 118211661586583) (lf 134153237332024) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606910140) (lf 9003074038853966594068) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 3691192343) (lf 1117002668414926864) (lf 3691192343) (lf 3691192343)) (node (lf 106115557187765) (lf 1116998273186922554) (lf 106115557187765) (lf 106115557187765)) (node (lf 1892581) (lf 12818645084) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 1098976173398655026) (lf 3178773) (lf 3178773))) (node (node (lf 88521223348365) (lf 8855337958876459368472) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023109831) (lf 8855419053356566134862) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104127639757) (lf 1098981670956531720) (lf 139104127639757) (lf 139104127639757)) (node (lf 3162439) (lf 1062952873401057340) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 900827137522073616) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 864790088797028396) (lf 1433647) (lf 1433647)) (node (lf 1695889) (lf 1062930883168428052) (lf 1695889) (lf 1695889)) (node (lf 16577880279) (lf 1062926485121990668) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784716) (lf 684626311150501904) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 93696104730989123407855638) (lf 7084387492795500675124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384969) (lf 1098981670956818492) (lf 14564384969) (lf 14564384969)) (node (lf 2056431) (lf 1062952873400696870) (lf 2056431) (lf 2056431))) (node (node (lf 31337759301653) (lf 7379400274593406222360) (lf 31337759301653) (lf 31337759301653)) (node (lf 516155) (lf 1117002671636152384) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 882782497342062600) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 1062957271447273528) (lf 3473695) (lf 3473695))) (node (node (lf 778263) (lf 810733698323677212) (lf 778263) (lf 778263)) (node (lf 57729259970569) (lf 97862910623752) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943823) (lf 118754235842568) (lf 16040943823) (lf 16040943823)) (node (lf 3162451) (lf 1062957271447470148) (lf 3162451) (lf 3162451)))) (node (node (node (lf 5033517067) (lf 136352529317912) (lf 5033517067) (lf 5033517067)) (node (lf 131954281660560) (lf 136351924568108) (lf 131954281660560) (lf 131954281660560)) (node (lf 12470512453668770955282) (lf 891806191083634730) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615707) (lf 972858889278521364) (lf 8389615707) (lf 8389615707))) (node (node (lf 10403094675) (lf 1116978479158755344) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 7896125296833490157620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398212635) (lf 945864779774967878) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105585) (lf 7969840210036866383914) (lf 2105585) (lf 2105585))) (node (node (lf 118757524684948) (lf 6715398552731947221016) (lf 118757524684948) (lf 118757524684948)) (node (lf 1597507) (lf 7600977402648716738632) (lf 1597507) (lf 1597507)) (node (lf 13282160193960349040712) (lf 103358119854088) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408175) (lf 118753430536248) (lf 3408175) (lf 3408175))) (node (node (lf 2214830097) (lf 6862999529118679597084) (lf 2214830097) (lf 2214830097)) (node (lf 120410416455883) (lf 129755190755336) (lf 120410416455883) (lf 120410416455883)) (node (lf 17248952557) (lf 765688906225369100) (lf 17248952557) (lf 17248952557)) (node (lf 3277149) (lf 945866979402203210) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 286739) (lf 3260781) (lf 286739) (lf 286739)) (node (lf 30239724199943) (lf 7527136358968959959068) (lf 30239724199943) (lf 30239724199943)) (node (lf 59929625468941) (lf 105012756447244) (lf 59929625468941) (lf 59929625468941)) (node (lf 1675407238955417700) (lf 1098955282677432332) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 81000834017446539126980612) (lf 900827140340645946) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1089971177462849682) (lf 1080981565829988396) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134154513055892) (lf 1098976173398679602) (lf 134154513055892) (lf 134154513055892)) (node (lf 114852675792889672658288700) (lf 9002902902068126203924) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12147925139) (lf 7379517363785671557136) (lf 12147925139) (lf 12147925139)) (node (lf 68723570860077) (lf 8855337975369133785142) (lf 68723570860077) (lf 68723570860077)) (node (lf 778319) (lf 1062964973599031378) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 9002857882564526833714) (lf 3326217) (lf 3326217))) (node (node (lf 51129505521677) (lf 7600896311467144855576) (lf 51129505521677) (lf 51129505521677)) (node (lf 13758931077) (lf 7896134317226884448332) (lf 13758931077) (lf 13758931077)) (node (lf 68727060930667) (lf 6174474248) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408193) (lf 909830485801779260) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 128655344124075) (lf 9298077833243826683932) (lf 128655344124075) (lf 128655344124075)) (node (lf 13893197967) (lf 882810540257738772) (lf 13893197967) (lf 13893197967)) (node (lf 16712114357) (lf 891789699013197836) (lf 16712114357) (lf 16712114357))) (node (node (lf 9731956875) (lf 136353133649996) (lf 9731956875) (lf 9731956875)) (node (lf 134702859460787) (lf 8855337970971087274030) (lf 134702859460787) (lf 134702859460787)) (node (lf 972895731106496662) (lf 909832140706365500) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1056879) (lf 1098976173398310950) (lf 1056879) (lf 1056879))) (node (node (lf 10268893331) (lf 1117005966949859344) (lf 10268893331) (lf 10268893331)) (node (lf 139100906021045) (lf 8855337977568157040698) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925351) (lf 129755190755432) (lf 1925351) (lf 1925351)) (node (lf 3326229) (lf 909830483788398648) (lf 3326229) (lf 3326229))) (node (node (lf 720662262378037388) (lf 8043699234030272217112) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486430125394151096454) (lf 1135043459364651086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080994218402152652) (lf 107759119400968) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3293511) (lf 7969885260326791331908) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13745036271623) (lf 981891930814890000) (lf 13745036271623) (lf 13745036271623)) (node (lf 11745452175) (lf 1080962874132037676) (lf 11745452175) (lf 11745452175)) (node (lf 1974473) (lf 105014769303590) (lf 1974473) (lf 1974473)) (node (lf 16577650871) (lf 846758097832951828) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187983) (lf 7379382255796850196496) (lf 1187983) (lf 1187983)) (node (lf 1107989974220161174) (lf 7379562419573154644020) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777865) (lf 909834883244310596) (lf 1777865) (lf 1777865)) (node (lf 1958079) (lf 1062968266563715110) (lf 1958079) (lf 1958079))) (node (node (lf 48929945329673) (lf 9297861658262689251352) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564859) (lf 8043699256020504772672) (lf 1564859) (lf 1564859)) (node (lf 1941733) (lf 76972793364488) (lf 1941733) (lf 1941733)) (node (lf 3211559) (lf 108858631045176) (lf 3211559) (lf 3211559))) (node (node (lf 1319063) (lf 900805692213264412) (lf 1319063) (lf 1319063)) (node (lf 14564270279) (lf 103360468844552) (lf 14564270279) (lf 14564270279)) (node (lf 16040714415) (lf 129749620686856) (lf 16040714415) (lf 16040714415)) (node (lf 3293523) (lf 9003074065242245660740) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13624254603) (lf 918820090991370268) (lf 13624254603) (lf 13624254603)) (node (lf 63225610002451) (lf 1080969471201902636) (lf 63225610002451) (lf 63225610002451)) (node (lf 16309248211) (lf 972870984376451114) (lf 16309248211) (lf 16309248211)) (node (lf 16980599027) (lf 1098959680723943444) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161207443) (lf 864770297587662864) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393259) (lf 7896134304032744914996) (lf 138001394393259) (lf 138001394393259)) (node (lf 137453652033738) (lf 1062958370959122502) (lf 137453652033738) (lf 137453652033738)) (node (lf 3187075) (lf 7969876238833885413418) (lf 3187075) (lf 3187075))) (node (node (lf 3959660571) (lf 7527055291976643887128) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 1117004871196311624) (lf 680003) (lf 680003)) (node (lf 1621357445551784008) (lf 846770192460890120) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3162419) (lf 6980075576) (lf 3162419) (lf 3162419))) (node (node (lf 4362346513) (lf 7600869292068403839004) (lf 4362346513) (lf 4362346513)) (node (lf 129207314768011) (lf 860268902083624972) (lf 129207314768011) (lf 129207314768011)) (node (lf 7852679251) (lf 765688909446594572) (lf 7852679251) (lf 7852679251)) (node (lf 3514795) (lf 1062960569982353482) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 7527172387765978988572) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886871749) (lf 1062954524816015372) (lf 130305886871749) (lf 130305886871749)) (node (lf 13724936101522781798452) (lf 846753701934104588) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 112710479126669) (lf 963877535526600768) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638579221) (lf 1135039055815114796) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151126) (lf 111057050353720) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067180221) (lf 9002956945263654748180) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 99516071190661) (lf 7379562399781945344016) (lf 99516071190661) (lf 99516071190661)) (node (lf 68723839311925) (lf 8043699250522946633782) (lf 68723839311925) (lf 68723839311925)) (node (lf 843877) (lf 118760074346584) (lf 843877) (lf 843877)) (node (lf 3326221) (lf 9002902918560800620594) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569869) (lf 7379562404179991855128) (lf 51131384569869) (lf 51131384569869)) (node (lf 56630687899719) (lf 8855401037858544992332) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129722662957) (lf 882808885621522440) (lf 62129722662957) (lf 62129722662957)) (node (lf 3522881) (lf 8707809062073997606972) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 33538124898317) (lf 8043744272225569259548) (lf 33538124898317) (lf 33538124898317)) (node (lf 1071970524325265550) (lf 945860935041040404) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9298276040563618513076) (lf 909804097522712588) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11745222791) (lf 136353267867726) (lf 11745222791) (lf 11745222791)) (node (lf 12685058197) (lf 1117005968963125294) (lf 12685058197) (lf 12685058197)) (node (lf 1777753) (lf 105015977672764) (lf 1777753) (lf 1777753)) (node (lf 974959) (lf 6174474278) (lf 974959) (lf 974959))) (node (node (lf 12282159251) (lf 1117024658647810064) (lf 12282159251) (lf 12282159251)) (node (lf 139101174472861) (lf 9298077849736501100602) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925315) (lf 1099008064269221996) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 103361072824376) (lf 3375389) (lf 3375389))) (node (node (lf 846764701413179532) (lf 8855364980474223640600) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 48933166964805) (lf 1135043461646352496) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 972886377069330440) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 7969903274725300846660) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9739988966106397196292) (lf 878287699444989976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1581231) (lf 864791188308672556) (lf 1581231) (lf 1581231)) (node (lf 1728595) (lf 107758515421222) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284696) (lf 801722101290909716) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1543675923) (lf 1116976280135467024) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 8855301945472603127860) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564270233) (lf 107758515617860) (lf 14564270233) (lf 14564270233)) (node (lf 8657969217) (lf 882798990016839722) (lf 8657969217) (lf 8657969217))) (node (node (lf 84628054144109948558278664) (lf 837753097467297816) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11806208975238779568160) (lf 7896134310629814681664) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274567) (lf 846758097832804360) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 972888576092618808) (lf 3326247) (lf 3326247))) (node (node (lf 1269903) (lf 1080949679992438812) (lf 1269903) (lf 1269903)) (node (lf 50033081294923) (lf 108858027065352) (lf 50033081294923) (lf 50033081294923)) (node (lf 70926084186217) (lf 7969660049559096819724) (lf 70926084186217) (lf 70926084186217)) (node (lf 3490135) (lf 8707773038774536716358) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13624369291) (lf 100060054863916) (lf 13624369291) (lf 13624369291)) (node (lf 92487031301390908245950482) (lf 927851479636181036) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14564352149) (lf 1062942977796333610) (lf 14564352149) (lf 14564352149)) (node (lf 16846315739) (lf 7748479269057321205780) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 136349105881104) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 9298122882434240004148) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126020317460381850) (lf 972888576562495562) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3252619) (lf 846774590507515954) (lf 3252619) (lf 3252619))) (node (node (lf 10537361555) (lf 7084360455804573614104) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 8855365006862502707272) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 1062942977795899400) (lf 7181262891) (lf 7181262891)) (node (lf 3424565) (lf 134148204068920) (lf 3424565) (lf 3424565))) (node (node (lf 10805780625) (lf 9297969746852769595420) (lf 10805780625) (lf 10805780625)) (node (lf 8634058123378647646346) (lf 801717705861644300) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 111830139851395719213236274) (lf 801717706465624076) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3260771) (lf 118754235875416) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 90117) (lf 3228009) (lf 1099008059235991656) (lf 90117)) (node (lf 319523) (lf 9297978754052024352796) (lf 319523) (lf 319523)) (node (lf 42336231399437) (lf 882782499154460684) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880275) (lf 891789696731381772) (lf 16577880275) (lf 16577880275))) (node (node (lf 24740152582155) (lf 878304193596047406) (lf 24740152582155) (lf 24740152582155)) (node (lf 102816485367955) (lf 927853678659469356) (lf 102816485367955) (lf 102816485367955)) (node (lf 14564237461) (lf 909824987639660594) (lf 14564237461) (lf 14564237461)) (node (lf 9298289549712696230074) (lf 9002857866071852417044) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182836931262867980292) (lf 7084360451406527102992) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738222026797) (lf 1116994974383554614) (lf 35738222026797) (lf 35738222026797)) (node (lf 1567320846287716428) (lf 1062960569982378058) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3326211) (lf 1062947375842525234) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 9297969744653746339864) (lf 14698111123) (lf 14698111123)) (node (lf 97926681079912863791333380) (lf 9298122893429356281928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943819) (lf 1098976173398310920) (lf 16040943819) (lf 16040943819)) (node (lf 3277113) (lf 7969876248729490063420) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1204363) (lf 3424627) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 1117002669220233244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 81370236108820) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980549875) (lf 7453367388276404027404) (lf 16980549875) (lf 16980549875))) (node (node (lf 918820095555379338) (lf 981894683016511560) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 33538930286613) (lf 7084369475098456277038) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 12818645048) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609606975724) (lf 1062930883168403476) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12147925125) (lf 7600959357463881646096) (lf 12147925125) (lf 12147925125)) (node (lf 68723570810925) (lf 1135043457754038326) (lf 68723570810925) (lf 68723570810925)) (node (lf 942147) (lf 1062968266563772504) (lf 942147) (lf 942147)) (node (lf 3490065) (lf 972875382221635634) (lf 3490065) (lf 3490065))) (node (node (lf 86322065875085) (lf 7527172385566955733016) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821732469624815622) (lf 8043744299713359953998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110016824881924623630630988) (lf 103360267517960) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3260741) (lf 103361073086524) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 113262784528419) (lf 1105927) (lf 1105927)) (node (lf 1351139265865949226) (lf 136351119163436) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1695945) (lf 105013293416468) (lf 1695945) (lf 1695945)) (node (lf 16712130791) (lf 9002983962463372509196) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143082815497) (lf 136355549569136) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339772796967) (lf 7379517383576880857140) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777879) (lf 1062954528037240892) (lf 1777879) (lf 1777879)) (node (lf 2105583) (lf 972880879511109670) (lf 2105583) (lf 2105583))) (node (node (lf 7896026202252887867526) (lf 6715317487938654404632) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1135011022429913244) (lf 7527172407557188288576) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7852597349) (lf 801717702841434120) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 972885277557686328) (lf 3522845) (lf 3522845))) (node (node (lf 221199) (lf 9298239960631389061144) (lf 221199) (lf 221199)) (node (lf 57729259986953) (lf 12818104328) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194347) (lf 111057654333448) (lf 16175194347) (lf 16175194347)) (node (lf 3440975) (lf 972885278631592004) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2885787659) (lf 927848735823216664) (lf 2885787659) (lf 2885787659)) (node (lf 1581201) (lf 864793387331960876) (lf 1581201) (lf 1581201)) (node (lf 12470512453668972421186) (lf 105014769418282) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 140754200461528) (lf 891794094777892884) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 5570453523) (lf 7379400270195359711248) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 8855337974269622157364) (lf 33539064487979) (lf 33539064487979)) (node (lf 1794139) (lf 1098986074036666436) (lf 1794139) (lf 1794139)) (node (lf 17249018097) (lf 1062942977796014122) (lf 17249018097) (lf 17249018097))) (node (node (lf 87971199107220) (lf 1080947480969183256) (lf 87971199107220) (lf 87971199107220)) (node (lf 12953559201) (lf 9298140903429819285568) (lf 12953559201) (lf 12953559201)) (node (lf 16577781959) (lf 1062930883167813640) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 115454895603768) (lf 3391789) (lf 3391789))) (node (node (lf 855771900466610318) (lf 1116988375568859164) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 99740291179273090748661770) (lf 6376095752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194349) (lf 846753699786440716) (lf 16175194349) (lf 16175194349)) (node (lf 3490139) (lf 108858631225414) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (node (lf 1876149) (lf 1116994972638724124) (lf 1876149) (lf 1876149)) (node (lf 59929625468997) (lf 945832893937762316) (lf 59929625468997) (lf 59929625468997)) (node (lf 16309182643) (lf 76971988418572) (lf 16309182643) (lf 16309182643))) (node (node (lf 42334217805837) (lf 900818886352986164) (lf 42334217805837) (lf 42334217805837)) (node (lf 133603213598867) (lf 981897974504865836) (lf 133603213598867) (lf 133603213598867)) (node (lf 118761350267028) (lf 1062954527366152242) (lf 118761350267028) (lf 118761350267028)) (node (lf 68727329235005) (lf 9002893894868871446548) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10268876947) (lf 8855247882485865283600) (lf 10268876947) (lf 10268876947)) (node (lf 33539064504349) (lf 9298023804341949300790) (lf 33539064504349) (lf 33539064504349)) (node (lf 1567320846287601692) (lf 115455097012306) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 3227913) (lf 846774592655032370) (lf 3227913) (lf 3227913))) (node (node (lf 8043618171440365453450) (lf 7084387477402337886232) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15369576645) (lf 1117024662405906504) (lf 15369576645) (lf 15369576645)) (node (lf 15772246187) (lf 111055640920072) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 9002893916859104002108) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3309941) (lf 1089541) (lf 1089541)) (node (lf 129205167055019) (lf 8043699236229295472668) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920488879339913230) (lf 105013293023252) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104933028021) (lf 8707745985290935238668) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3154255887) (lf 927853686511222860) (lf 3154255887) (lf 3154255887)) (node (lf 11363716799950966136882) (lf 7527136368864564609070) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804116164759) (lf 134148203995192) (lf 135804116164759) (lf 135804116164759)) (node (lf 1139548161054703804) (lf 93462246801446) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5838675991) (lf 9298059812248247402512) (lf 5838675991) (lf 5838675991)) (node (lf 106115557187741) (lf 9298023806540972556346) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925349) (lf 6980100188) (lf 1925349) (lf 1925349)) (node (lf 3195157) (lf 1098976173398753330) (lf 3195157) (lf 3195157))) (node (node (lf 103914654638221) (lf 1117002668951797784) (lf 103914654638221) (lf 103914654638221)) (node (lf 127007486173319) (lf 1117012568180473934) (lf 127007486173319) (lf 127007486173319)) (node (lf 139104127590605) (lf 891820483057057800) (lf 139104127590605) (lf 139104127590605)) (node (lf 3211591) (lf 1098981670956892220) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355835527) (lf 918841536031588368) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 900818886352863276) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679561) (lf 1098959680724000788) (lf 1679561) (lf 1679561)) (node (lf 16577880247) (lf 1098955282677825548) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971784712) (lf 6641512492847125954576) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135801968418967) (lf 7379535397975390371892) (lf 135801968418967) (lf 135801968418967)) (node (lf 16711885015) (lf 891820491177246788) (lf 16711885015) (lf 16711885015)) (node (lf 2056383) (lf 1098981670956531750) (lf 2056383) (lf 2056383))) (node (node (lf 31337759301641) (lf 7526974227183351070744) (lf 31337759301641) (lf 31337759301641)) (node (lf 516151) (lf 9298059838636526469184) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 891789696731021320) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 1098986069003108408) (lf 3490079) (lf 3490079))) (node (node (lf 778255) (lf 819740897712635932) (lf 778255) (lf 778255)) (node (lf 57730333745161) (lf 12818251784) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943791) (lf 1062968266563715080) (lf 16040943791) (lf 16040943791)) (node (lf 3195219) (lf 1098986069003305028) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9597722763) (lf 878307490923020316) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 1135009369000722476) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 909820589593149482) (lf 14698602707) (lf 14698602707)) (node (lf 8389615675) (lf 81370034929684) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013707411) (lf 9297861653864642740240) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648939) (lf 8855355988668131672116) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961242) (lf 972886377539240006) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248952513) (lf 846770195413827626) (lf 17248952513) (lf 17248952513))) (node (node (lf 118757994471574) (lf 6862972505321892069400) (lf 118757994471574) (lf 118757994471574)) (node (lf 565315) (lf 7896125307828606435400) (lf 565315) (lf 565315)) (node (lf 1621357445551800420) (lf 118753161691144) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3440943) (lf 118754235842616) (lf 3440943) (lf 3440943))) (node (node (lf 4362346525) (lf 7084360458003596869660) (lf 4362346525) (lf 4362346525)) (node (lf 129207314784459) (lf 129749620613128) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974509) (lf 7231889365801174908940) (lf 1974509) (lf 1974509)) (node (lf 3293533) (lf 972888577166475338) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309933) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628003266567) (lf 8043645193033766928412) (lf 56628003266567) (lf 56628003266567)) (node (lf 13758980293) (lf 76972190040076) (lf 13758980293) (lf 13758980293)) (node (lf 13724936101522781798452) (lf 7231970430594467725324) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 81000834017453136196747268) (lf 900827140743299136) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1089973376486105234) (lf 136353803845676) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 134154915709076) (lf 105015977410616) (lf 134154915709076) (lf 134154915709076)) (node (lf 114852675792889672121417788) (lf 909808494763917332) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86321931657349) (lf 1116992772810129424) (lf 86321931657349) (lf 86321931657349)) (node (lf 68723570860061) (lf 1117002670965063734) (lf 68723570860061) (lf 68723570860061)) (node (lf 2105561) (lf 1062964968028889170) (lf 2105561) (lf 2105561)) (node (lf 3178765) (lf 882803389674061874) (lf 3178765) (lf 3178765))) (node (node (lf 33537050976269) (lf 7896044216647034552344) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412634141899923931268) (lf 8043708269816829296716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129722712141) (lf 6979780616) (lf 62129722712141) (lf 62129722712141)) (node (lf 3440961) (lf 8707773033276978577468) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 128654538793098) (lf 7896134290838605381660) (lf 128654538793098) (lf 128654538793098)) (node (lf 16040714439) (lf 882786897200971796) (lf 16040714439) (lf 16040714439)) (node (lf 16980549861) (lf 8707754992490189996044) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956871) (lf 963883583041880142) (lf 9731956871) (lf 9731956871)) (node (lf 12148170901) (lf 1117002670428192814) (lf 12148170901) (lf 12148170901)) (node (lf 1108004270019068054) (lf 909830485197799484) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1056863) (lf 103358120001574) (lf 1056863) (lf 1056863))) (node (node (lf 10268893319) (lf 8043744265628499492880) (lf 10268893319) (lf 10268893319)) (node (lf 139100906021021) (lf 1117002671233499194) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 129749620686943) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 945859281344233528) (lf 3424537) (lf 3424537))) (node (node (lf 846764701413228692) (lf 8855355973274968883224) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8486466154191170060422) (lf 8855419057754612645974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135039063399416012) (lf 1062957271447273480) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3342663) (lf 891820484533469252) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40133315338247) (lf 136352529252368) (lf 40133315338247) (lf 40133315338247)) (node (lf 16040452267) (lf 136351521865772) (lf 16040452267) (lf 16040452267)) (node (lf 1646737) (lf 105015306240038) (lf 1646737) (lf 1646737)) (node (lf 9150697582724241866934) (lf 1098959680723795988) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187981) (lf 7526956208386795044880) (lf 1187981) (lf 1187981)) (node (lf 135252682399894) (lf 7527136372163099492404) (lf 135252682399894) (lf 135252682399894)) (node (lf 2040025) (lf 945863686705791044) (lf 2040025) (lf 2040025)) (node (lf 1153058960071049406) (lf 801734195918815274) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 48932092846101) (lf 783709901133545496) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564855) (lf 8855355995265201438784) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 1062926485121237000) (lf 16443547845) (lf 16443547845)) (node (lf 3227943) (lf 1062958370958917688) (lf 3227943) (lf 3227943))) (node (node (lf 1319055) (lf 918820090991181852) (lf 1319055) (lf 1319055)) (node (lf 14564270277) (lf 107764957872136) (lf 14564270277) (lf 14564270277)) (node (lf 8855513644349823500462) (lf 1099008059235991560) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342675) (lf 7969903275824812474438) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11476787339) (lf 927848736091652124) (lf 11476787339) (lf 11476787339)) (node (lf 63225878437907) (lf 136352327270444) (lf 63225878437907) (lf 63225878437907)) (node (lf 8929206034056095482002) (lf 93464864456746) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599019) (lf 7231970434992514236436) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 900799095143497744) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 1117005969365778484) (lf 138001260109995) (lf 138001260109995)) (node (lf 120410617757850) (lf 1098987168514957382) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195139) (lf 882798992432857130) (lf 3195139) (lf 3195139))) (node (node (lf 6107144219) (lf 1116988375300423704) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 9298077857433082495048) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 882798990016725000) (lf 1925227) (lf 1925227)) (node (lf 3277107) (lf 129749620588600) (lf 3277107) (lf 3277107))) (node (node (lf 10805813401) (lf 7896017197248293535772) (lf 10805813401) (lf 10805813401)) (node (lf 8634058124478226456770) (lf 666609717040283660) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7852679219) (lf 801717703244398604) (lf 7852679219) (lf 7852679219)) (node (lf 3162467) (lf 1098989367538286666) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 7600959364060951412764) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 1062926485121916940) (lf 130305886871693) (lf 130305886871693)) (node (lf 1675407238955302964) (lf 846753702739410956) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 112710479093893) (lf 1080971125838446656) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864371) (lf 138555109113900) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215052822) (lf 118753161895992) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224719085) (lf 972858889547218964) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268876933) (lf 7527136352371890192400) (lf 10268876933) (lf 10268876933)) (node (lf 35738221912093) (lf 1117004869988352054) (lf 35738221912093) (lf 35738221912093)) (node (lf 876645) (lf 118753631895640) (lf 876645) (lf 876645)) (node (lf 3375377) (lf 909824987438334002) (lf 3375377) (lf 3375377))) (node (node (lf 85835946946058649289785356) (lf 7527136356769936703512) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 47833655336967) (lf 1117010369022967884) (lf 47833655336967) (lf 47833655336967)) (node (lf 68727060930637) (lf 891816085010481160) (lf 68727060930637) (lf 68727060930637)) (node (lf 3547567) (lf 9002956967253887303740) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155205) (lf 3539325) (lf 1155205) (lf 1155205)) (node (lf 59927477723179) (lf 1117010365801742364) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893214409) (lf 945837291984273428) (lf 13893214409) (lf 13893214409)) (node (lf 7986896983) (lf 8707773006888699510796) (lf 7986896983) (lf 7986896983))) (node (node (lf 13892968591) (lf 981902379597906006) (lf 13892968591) (lf 13892968591)) (node (lf 16443220149) (lf 1117010367009701934) (lf 16443220149) (lf 16443220149)) (node (lf 48934106505241) (lf 103360469106748) (lf 48934106505241) (lf 48934106505241)) (node (lf 909407) (lf 129749620293670) (lf 909407) (lf 909407))) (node (node (lf 14429642899) (lf 1135043455203901456) (lf 14429642899) (lf 14429642899)) (node (lf 139100905971869) (lf 1117005969768431674) (lf 139100905971869) (lf 139100905971869)) (node (lf 1990851) (lf 1099008059235991647) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 1062952873400696888) (lf 3391773) (lf 3391773))) (node (node (lf 270363) (lf 1117005967486730264) (lf 270363) (lf 270363)) (node (lf 57729259987013) (lf 105012755791880) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211051) (lf 108857825738760) (lf 7584211051) (lf 7584211051)) (node (lf 3260747) (lf 909834883042984004) (lf 3260747) (lf 3260747)))) (node (node (node (lf 79791760533807327459983364) (lf 83567380365336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433745) (lf 900819985864507436) (lf 1433745) (lf 1433745)) (node (lf 63228026216531) (lf 108858027065382) (lf 63228026216531) (lf 63228026216531)) (node (lf 140754200477940) (lf 801722103706828820) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1812111379) (lf 9297843639466133225488) (lf 1812111379) (lf 1812111379)) (node (lf 35737953542169) (lf 1116998272784269364) (lf 35737953542169) (lf 35737953542169)) (node (lf 16711885001) (lf 107764958167108) (lf 16711885001) (lf 16711885001)) (node (lf 17249050873) (lf 909820588183715882) (lf 17249050873) (lf 17249050873))) (node (node (lf 84628054252200188107210772) (lf 864774695634173976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11806492703664705601592) (lf 8043708263219759530048) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274535) (lf 882786895388639240) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 111056849027128) (lf 3162411) (lf 3162411))) (node (node (lf 1564827) (lf 136349911187484) (lf 1564827) (lf 1564827)) (node (lf 58829979623499) (lf 111057050353672) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792662171752) (lf 666609717644263436) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3178841) (lf 7969939304621831503942) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13624500363) (lf 109964249595948) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 963880277192015916) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443400389) (lf 1098971775352168490) (lf 16443400389) (lf 16443400389)) (node (lf 16846315707) (lf 7969840197942238478356) (lf 16846315707) (lf 16846315707))) (node (node (lf 29139004497941) (lf 1134986279256424464) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150619963546) (lf 1117012566435643444) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605901) (lf 111057050501194) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260675) (lf 882803388063350834) (lf 3260675) (lf 3260675))) (node (node (lf 10537361547) (lf 7379508360984463310872) (lf 10537361547) (lf 10537361547)) (node (lf 1613893) (lf 1117005970707955784) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 97860293378056) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 1099008059235991608) (lf 3359031) (lf 3359031))) (node (node (lf 1319065) (lf 6863008536317934354460) (lf 1319065) (lf 1319065)) (node (lf 8634058124478159274122) (lf 105012756152332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 8707664920497642422284) (lf 16577896691) (lf 16577896691)) (node (lf 3309923) (lf 1062968266563747928) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155653) (lf 3260777) (lf 155653) (lf 155653)) (node (lf 352291) (lf 7084387479601361141788) (lf 352291) (lf 352291)) (node (lf 59929625469003) (lf 891789698409218060) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880243) (lf 909804095509299212) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957921293) (lf 900827139535339566) (lf 24740957921293) (lf 24740957921293)) (node (lf 133603213615283) (lf 1080976068271767596) (lf 133603213615283) (lf 133603213615283)) (node (lf 16443449493) (lf 972882534818578482) (lf 16443449493) (lf 16443449493)) (node (lf 2072701) (lf 7305793440084505690132) (lf 2072701) (lf 2072701))) (node (node (lf 10182836931263069331460) (lf 7379508356586416799760) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 35738222026781) (lf 7379562420672666271798) (lf 35738222026781) (lf 35738222026781)) (node (lf 1567303803656044572) (lf 1098989367538212938) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3350935) (lf 1098976173398360114) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 6863008534118911098904) (lf 12550627467) (lf 12550627467)) (node (lf 11953940559313576148996) (lf 8855419050058031251528) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943787) (lf 103358120001544) (lf 16040943787) (lf 16040943787)) (node (lf 3309881) (lf 882808887232200764) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597579) (lf 3178869) (lf 1597579) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 9298059818845317169180) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1062962225558880396) (lf 860280997248581652) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104664576181) (lf 7969876222341210996748) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 918820095354028164) (lf 1080973874818842696) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64325524332597) (lf 1116992774823395374) (lf 64325524332597) (lf 64325524332597)) (node (lf 119311441649815) (lf 129755190755384) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131196) (lf 1098959680724238356) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6641530511650192507012) (lf 7896107262643771342864) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 68723570810909) (lf 7379562422871689527354) (lf 68723570810909) (lf 68723570810909)) (node (lf 942115) (lf 1098997069152944216) (lf 942115) (lf 942115)) (node (lf 3522833) (lf 9002983983354093436978) (lf 3522833) (lf 3522833))) (node (node (lf 103914386186389) (lf 7600959361861928157208) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217821735768159698950) (lf 8855401038958056620110) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110016382146554406048989228) (lf 103361072824328) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3293509) (lf 1062952873400959036) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 878287698908119056) (lf 2617319431) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 819754091852234796) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13893181585) (lf 81370840555540) (lf 13893181585) (lf 13893181585)) (node (lf 16712130775) (lf 76972794019852) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035172900632860393480) (lf 138555109695612) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 30239992635415) (lf 1116992775226048564) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384969) (lf 1062952873400983612) (lf 14564384969) (lf 14564384969)) (node (lf 2105535) (lf 103360267517990) (lf 2105535) (lf 2105535))) (node (node (lf 1253401) (lf 6862891440528599253016) (lf 1253401) (lf 1253401)) (node (lf 1135012671898681500) (lf 7600959383852160712768) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 7047258181) (lf 76969572139016) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 107758314094648) (lf 3359007) (lf 3359007))) (node (node (lf 778267) (lf 1135043455740772376) (lf 778267) (lf 778267)) (node (lf 57730333745221) (lf 105014769303560) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175194343) (lf 1062960569982205960) (lf 16175194343) (lf 16175194343)) (node (lf 3490127) (lf 8707836088069808390212) (lf 3490127) (lf 3490127)))) (node (node (node (lf 5033271307) (lf 963877532842246168) (lf 5033271307) (lf 5033271307)) (node (lf 1974465) (lf 900822184887795756) (lf 1974465) (lf 1974465)) (node (lf 12470404365078690807826) (lf 882810541734133802) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2056315) (lf 909808493555810324) (lf 2056315) (lf 2056315))) (node (node (lf 82814444134824463330082835) (lf 7526974222785304559632) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 94905178124558541550665770) (lf 1117002670830846004) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398278219) (lf 1098986069003329604) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105593) (lf 1098971775351849002) (lf 2105593) (lf 2105593))) (node (node (lf 972865490711134356) (lf 136349642752024) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 17248559293) (lf 1117024661869035584) (lf 17248559293) (lf 17248559293)) (node (lf 135255904018630) (lf 1098959680723648520) (lf 135255904018630) (lf 135255904018630)) (node (lf 3457325) (lf 1062964968028782648) (lf 3457325) (lf 3457325))) (node (node (lf 1318945) (lf 9297942725255005323292) (lf 1318945) (lf 1318945)) (node (lf 99740291233316286277107722) (lf 12818645000) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974511) (lf 972854491231862796) (lf 1974511) (lf 1974511)) (node (lf 3178845) (lf 1062958370959097926) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 286727) (lf 3195245) (lf 286727) (lf 286727)) (node (lf 1876101) (lf 9297996768450533867548) (lf 1876101) (lf 1876101)) (node (lf 51132458639373) (lf 972882532268441612) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224480056519836713138) (lf 76972793724940) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 80999653353768227677749252) (lf 837769590745808950) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837769598330101906) (lf 1080977167783411756) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 134154915823764) (lf 1098976173398417458) (lf 134154915823764) (lf 134154915823764)) (node (lf 68726792364093) (lf 891794097059708948) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 99516339626131) (lf 1116991673298485264) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723570860085) (lf 7527172402059630149686) (lf 68723570860085) (lf 68723570860085)) (node (lf 778331) (lf 115461539561554) (lf 778331) (lf 778331)) (node (lf 3260681) (lf 846774593460338738) (lf 3260681) (lf 3260681))) (node (node (lf 1286173) (lf 7379535382582227583000) (lf 1286173) (lf 1286173)) (node (lf 13490495621) (lf 9298239987019668127816) (lf 13490495621) (lf 13490495621)) (node (lf 9224444023324234301610) (lf 115454224302088) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3350935) (lf 891816087292264508) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 129204361715851) (lf 8855355975473992138780) (lf 129204361715851) (lf 129204361715851)) (node (lf 13893198023) (lf 81370236256276) (lf 13893198023) (lf 13893198023)) (node (lf 16712114405) (lf 9002893890470824935436) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301739535) (lf 963882483530252364) (lf 5301739535) (lf 5301739535)) (node (lf 11363716799950966136852) (lf 1116998272381616174) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 135804116066455) (lf 882810542942093372) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609204256956) (lf 846770192460890150) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 3691175955) (lf 8043699229632225706000) (lf 3691175955) (lf 3691175955)) (node (lf 139101174472891) (lf 7527172404258653405242) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990885) (lf 129749620613212) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 9003074055346641010738) (lf 3277077) (lf 3277077))) (node (node (lf 103914386137229) (lf 9298059816646293913624) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466157489772093634) (lf 9298140911126400680014) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9298240007368016167116) (lf 972885277557686280) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3227975) (lf 9003074060844199149628) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355901063) (lf 927848735286345744) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 918833285130780716) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1974477) (lf 1098983322371915796) (lf 1974477) (lf 1974477)) (node (lf 16577781975) (lf 9003074034455920082956) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971768328) (lf 6715299469142098378768) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 104465887019158) (lf 1116994974249336884) (lf 104465887019158) (lf 104465887019158)) (node (lf 14564384921) (lf 891820484734795844) (lf 14564384921) (lf 14564384921)) (node (lf 2023663) (lf 972886377069330470) (lf 2023663) (lf 2023663))) (node (node (lf 48929945346057) (lf 8855139800492854706200) (lf 48929945346057) (lf 48929945346057)) (node (lf 516143) (lf 7600977398250670227520) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 972854491231649800) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 972886377069330488) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614215221262) (lf 837755296490553372) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13490512069) (lf 6375800840) (lf 13490512069) (lf 13490512069)) (node (lf 16040911055) (lf 6980075528) (lf 16040911055) (lf 16040911055)) (node (lf 3227987) (lf 1062957271447568452) (lf 3227987) (lf 3227987)))) (node (node (node (lf 10403029131) (lf 900827138327379996) (lf 10403029131) (lf 10403029131)) (node (lf 32439284441139) (lf 900825483422728236) (lf 32439284441139) (lf 32439284441139)) (node (lf 16309215443) (lf 945860936517435434) (lf 16309215443) (lf 16309215443)) (node (lf 8255332443) (lf 81370840236052) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161191059) (lf 810727101253910544) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648923) (lf 1117004869854134324) (lf 103916399648923) (lf 103916399648923)) (node (lf 120410684874907) (lf 108858027245638) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105537) (lf 9002857878166480322602) (lf 2105537) (lf 2105537))) (node (node (lf 118757994471572) (lf 7084333434206809341976) (lf 118757994471572) (lf 118757994471572)) (node (lf 581699) (lf 8043699260418551283784) (lf 581699) (lf 581699)) (node (lf 13282160193960349040712) (lf 129749620146184) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506479) (lf 1062968266563715128) (lf 3506479) (lf 3506479))) (node (node (lf 2214797329) (lf 7379508363183486566428) (lf 2214797329) (lf 2214797329)) (node (lf 120410282221707) (lf 134153237331976) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105585) (lf 7305676342096147333132) (lf 2105585) (lf 2105585)) (node (lf 3342685) (lf 8707836091368343273546) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (node (lf 56628540137479) (lf 1116998271173656604) (lf 56628540137479) (lf 56628540137479)) (node (lf 15906480331) (lf 105012756545548) (lf 15906480331) (lf 15906480331)) (node (lf 1675407238955417652) (lf 7453331359479384997900) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 86321394720907) (lf 918841539252813888) (lf 86321394720907) (lf 86321394720907)) (node (lf 1089973376620322962) (lf 1080983764853276716) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1761367) (lf 107764957872184) (lf 1761367) (lf 1761367)) (node (lf 139105067245805) (lf 909808495569223700) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 99516339658901) (lf 7379535378184181071888) (lf 99516339658901) (lf 99516339658901)) (node (lf 35738221977645) (lf 9298059833138968330294) (lf 35738221977645) (lf 35738221977645)) (node (lf 1777825) (lf 1098993770618060882) (lf 1777825) (lf 1777825)) (node (lf 3244301) (lf 9002893911361545863218) (lf 3244301) (lf 3244301))) (node (node (lf 51129237020685) (lf 1116994972370288664) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 1117005970976391244) (lf 1630279) (lf 1630279)) (node (lf 62129722712109) (lf 129749620293640) (lf 62129722712109) (lf 62129722712109)) (node (lf 3473729) (lf 9002920938456868274236) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 128655344099466) (lf 8043708243428550230044) (lf 128655344099466) (lf 128655344099466)) (node (lf 13893165199) (lf 891794096455729172) (lf 13893165199) (lf 13893165199)) (node (lf 139104664461493) (lf 7969903243938975268876) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13892722831) (lf 981897981551394894) (lf 13892722831) (lf 13892722831)) (node (lf 16443154611) (lf 9298059828740921819182) (lf 16443154611) (lf 16443154611)) (node (lf 1108004270018969750) (lf 945860937725395004) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1007727) (lf 107756703383590) (lf 1007727) (lf 1007727))) (node (node (lf 12282175639) (lf 1117010364996435984) (lf 12282175639) (lf 12282175639)) (node (lf 106115557138589) (lf 9298059835337991585850) (lf 106115557138589) (lf 106115557138589)) (node (lf 1892547) (lf 134153237332072) (lf 1892547) (lf 1892547)) (node (lf 3473689) (lf 972880879511109688) (lf 3473689) (lf 3473689))) (node (node (lf 846764701413228684) (lf 1117004867975086104) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8486466157489704943750) (lf 9298140915524447191126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135037413930598604) (lf 909835981346619400) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3162443) (lf 891820485338775620) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40133315338245) (lf 702645107102547992) (lf 40133315338245) (lf 40133315338245)) (node (lf 16040452239) (lf 1135006070465789996) (lf 16040452239) (lf 16040452239)) (node (lf 1974417) (lf 12818251814) (lf 1974417) (lf 1974417)) (node (lf 136905775554777) (lf 765693304271880212) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1319057) (lf 7600743184681767469072) (lf 1319057) (lf 1319057)) (node (lf 35737953558581) (lf 7600923348458071916596) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777817) (lf 945863680263340100) (lf 1777817) (lf 1777817)) (node (lf 8658067569) (lf 9002812842170206535722) (lf 8658067569) (lf 8658067569))) (node (node (lf 48932092846089) (lf 810731499300421656) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564847) (lf 1117004870659440704) (lf 1564847) (lf 1564847)) (node (lf 2007269) (lf 1098955282677071880) (lf 2007269) (lf 2007269)) (node (lf 3260711) (lf 1098987168514752568) (lf 3260711) (lf 3260711))) (node (node (lf 1564833) (lf 927827290380140572) (lf 1564833) (lf 1564833)) (node (lf 118760746303684) (lf 107758515421192) (lf 118760746303684) (lf 118760746303684)) (node (lf 1974385) (lf 666609714423037964) (lf 1974385) (lf 1974385)) (node (lf 3359063) (lf 909835982554611782) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13624270987) (lf 963877533110681628) (lf 13624270987) (lf 13624270987)) (node (lf 92484965266054652776169490) (lf 1135012667535654956) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14564352197) (lf 105014769811498) (lf 14564352197) (lf 14564352197)) (node (lf 16980599003) (lf 7305757411287486660628) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161240211) (lf 927820693310373904) (lf 14161240211) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 9298086853637220974644) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 137453652033690) (lf 945866978798223434) (lf 137453652033690) (lf 137453652033690)) (node (lf 3219847) (lf 891806191687614506) (lf 3219847) (lf 3219847))) (node (node (lf 3959644179) (lf 6715425574329711493144) (lf 3959644179) (lf 3959644179)) (node (lf 1630403) (lf 7896134315027861192776) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 891806189405683720) (lf 7315742795) (lf 7315742795)) (node (lf 3309875) (lf 134148203970616) (lf 3309875) (lf 3309875))) (node (node (lf 12953329821) (lf 8855247889082935050268) (lf 12953329821) (lf 12953329821)) (node (lf 8043708269824413548682) (lf 105012756004876) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986896947) (lf 6936777489418304241676) (lf 7986896947) (lf 7986896947)) (node (lf 3195235) (lf 972892975212986450) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 32438747504683) (lf 7896107269240841109532) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906480325) (lf 1098983321835044876) (lf 15906480325) (lf 15906480325)) (node (lf 139104933028083) (lf 8707709956493916209164) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 702640716170477700) (lf 136352529645632) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538661834773) (lf 7379508373079091216430) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038389123694614) (lf 118760074313784) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304224719037) (lf 8707836061681529323540) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12147957909) (lf 1116998270368350224) (lf 12147957909) (lf 12147957909)) (node (lf 68723839311917) (lf 9298077847537477845046) (lf 68723839311917) (lf 68723839311917)) (node (lf 942181) (lf 118760074444888) (lf 942181) (lf 942181)) (node (lf 3408145) (lf 9002920932959310135346) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663781805736280084) (lf 8855301930079440338968) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821735768226848834) (lf 9298122895628379537484) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68727060930605) (lf 909830483788398600) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178821) (lf 972880879779774524) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 1117024659453116444) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695949) (lf 972882532805312532) (lf 1695949) (lf 1695949)) (node (lf 7986896951) (lf 972854491500707852) (lf 7986896951) (lf 7986896951))) (node (node (lf 7600842263877932630150) (lf 136353804738646) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443154581) (lf 1117024660661076014) (lf 16443154581) (lf 16443154581)) (node (lf 189121973370952) (lf 103361072848956) (lf 189121973370952) (lf 189121973370952)) (node (lf 115457138689183988937637950) (lf 134148203675686) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159239) (lf 702645107706527768) (lf 12282159239) (lf 12282159239)) (node (lf 864795044787683484) (lf 8855419042361449857082) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1089999768121016514) (lf 666609712007053320) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3440925) (lf 1098981670956531768) (lf 3440925) (lf 3440925))) (node (node (lf 270351) (lf 1117010365533306904) (lf 270351) (lf 270351)) (node (lf 40136939708425) (lf 76972189384712) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211023) (lf 108858631045128) (lf 7584211023) (lf 7584211023)) (node (lf 3293515) (lf 909834883848290372) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740205138888510980100) (lf 878307490654584856) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1974447) (lf 1080963973643681836) (lf 1974447) (lf 1974447)) (node (lf 50033618214931) (lf 12818645030) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153058410315284696) (lf 9002812830075578630164) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3422724115) (lf 702640709660016656) (lf 3422724115) (lf 3422724115)) (node (lf 1405154423445291032) (lf 9298023803242437673012) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14564270233) (lf 107759119622212) (lf 14564270233) (lf 14564270233)) (node (lf 17249050865) (lf 972870983906426922) (lf 17249050865) (lf 17249050865))) (node (node (lf 84628054252200188107210760) (lf 900803493190008856) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788228421268288241696) (lf 1117005970171084864) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986798631) (lf 891794094777597960) (lf 7986798631) (lf 7986798631)) (node (lf 3244331) (lf 1062960569982206008) (lf 3244331) (lf 3244331))) (node (node (lf 1237135) (lf 1134992876326191132) (lf 1237135) (lf 1237135)) (node (lf 50032947060747) (lf 115455096930312) (lf 50032947060747) (lf 50032947060747)) (node (lf 1657395039200723052) (lf 8707529812508821061644) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3211609) (lf 972886377337913414) (lf 3211609) (lf 3211609)))) (node (node (node (lf 7453250302387237781643) (lf 113262784528428) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816619602099) (lf 1080973869248479276) (lf 102816619602099) (lf 102816619602099)) (node (lf 14161584277) (lf 105015306289202) (lf 14161584277) (lf 14161584277)) (node (lf 16846250203) (lf 846758099980615700) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182728842672787832836) (lf 7379481334988652527632) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227823600260169882) (lf 1117024661063729204) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398229021) (lf 111063493050442) (lf 51133398229021) (lf 51133398229021)) (node (lf 3285391) (lf 972875381952938034) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 7600869289869380583448) (lf 12550643867) (lf 12550643867)) (node (lf 55530505183301) (lf 9298086864632337252424) (lf 55530505183301) (lf 55530505183301)) (node (lf 16846266603) (lf 846774590507466760) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 7305793462074738245692) (lf 3424567) (lf 3424567))) (node (node (lf 12953329809) (lf 7084369465202851627036) (lf 12953329809) (lf 12953329809)) (node (lf 1679437) (lf 860290892316508172) (lf 1679437) (lf 1679437)) (node (lf 16846332147) (lf 9002812825677532119052) (lf 16846332147) (lf 16846332147)) (node (lf 3342691) (lf 1062968266563846232) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 286725) (lf 3309929) (lf 286725) (lf 286725)) (node (lf 417827) (lf 7379535384781250838556) (lf 417827) (lf 417827)) (node (lf 51132458688525) (lf 909804096918732812) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315731) (lf 945832893065134092) (lf 16846315731) (lf 16846315731))) (node (node (lf 42333143965709) (lf 136352529498158) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816619585683) (lf 136353132675116) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443285653) (lf 97862910967858) (lf 16443285653) (lf 16443285653)) (node (lf 68727329366109) (lf 882786897804951572) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86321931657363) (lf 7527082309176361648144) (lf 86321931657363) (lf 86321931657363)) (node (lf 68723839311931) (lf 7527136373262611120182) (lf 68723839311931) (lf 68723839311931)) (node (lf 1567320846287716380) (lf 972892981051457618) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3178761) (lf 7231970451485188653106) (lf 3178761) (lf 3178761))) (node (node (lf 14698111115) (lf 7379517368183718068248) (lf 14698111115) (lf 14698111115)) (node (lf 11953940561512599404548) (lf 1117012567777820744) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846250187) (lf 107756703383560) (lf 16846250187) (lf 16846250187)) (node (lf 3326265) (lf 882808888037507132) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1597587) (lf 3195253) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 7600977378459460927516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 801722103908155412) (lf 1695823) (lf 1695823)) (node (lf 139104933028069) (lf 882782498953134092) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 918820095555379332) (lf 136352865214536) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 64325255864341) (lf 7084387489496965791790) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164807) (lf 129749620613176) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606975676) (lf 1098959680724336660) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1237015) (lf 8855337954478412857360) (lf 1237015) (lf 1237015)) (node (lf 68723570745373) (lf 7527136375461634375738) (lf 68723570745373) (lf 68723570745373)) (node (lf 106994141370981130044981282) (lf 1098997064119607384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391763) (lf 97863514947634) (lf 3391763) (lf 3391763))) (node (node (lf 103914386186381) (lf 7896107267041817853976) (lf 103914386186381) (lf 103914386186381)) (node (lf 127008023060679) (lf 9298122896727891165262) (lf 127008023060679) (lf 127008023060679)) (node (lf 110016824868412175078228012) (lf 1062952873400696840) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3342661) (lf 1098981670956793916) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764803079) (lf 878307490117713936) (lf 4764803079) (lf 4764803079)) (node (lf 1351139265865949196) (lf 837768490630152236) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1974479) (lf 1062954525352886292) (lf 1974479) (lf 1974479)) (node (lf 16712130743) (lf 1062926485121892364) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224988445433233416) (lf 5756068777307456864272) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633258023) (lf 9297978767246163886132) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885015) (lf 1098983325056270396) (lf 16711885015) (lf 16711885015)) (node (lf 2056439) (lf 103361072824358) (lf 2056439) (lf 2056439))) (node (node (lf 13745439023113) (lf 7084252369413516525592) (lf 13745439023113) (lf 13745439023113)) (node (lf 532543) (lf 8855337980866691924032) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 846753699786227720) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 107759119401016) (lf 3408159) (lf 3408159))) (node (node (lf 188431) (lf 783712100156801052) (lf 188431) (lf 188431)) (node (lf 48933166948361) (lf 105015306240008) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194287) (lf 115454895603720) (lf 16175194287) (lf 16175194287)) (node (lf 3539279) (lf 107759119597636) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2885902347) (lf 981891931351760920) (lf 2885902347) (lf 2885902347)) (node (lf 1974417) (lf 918836583665713196) (lf 1974417) (lf 1974417)) (node (lf 12470512451469747699730) (lf 882798991828877354) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615731) (lf 945837291111645204) (lf 8389615731) (lf 8389615731))) (node (node (lf 10134659219) (lf 7600761199080276983824) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 9298059832039456702516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626206978123) (lf 909835982755938374) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249018049) (lf 7231970447087142141994) (lf 17249018049) (lf 17249018049))) (node (node (lf 972865490711134356) (lf 1134990677302935576) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1153027620231151776) (lf 1135043458425126976) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 62129454227529) (lf 3758407688) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359023) (lf 1098993765584617528) (lf 3359023) (lf 3359023))) (node (node (lf 2214830105) (lf 6715425576528734748700) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 6980100104) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248952557) (lf 1062926485121449996) (lf 17248952557) (lf 17248952557)) (node (lf 3244381) (lf 1062958370959196230) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 155659) (lf 3244397) (lf 155659) (lf 155659)) (node (lf 15302295684) (lf 7379562406379015110684) (lf 15302295684) (lf 15302295684)) (node (lf 59928551661581) (lf 972854491702034444) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 1062926485121597452) (lf 2007157) (lf 2007157))) (node (node (lf 81000833945388945089052676) (lf 900827140072210486) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1089973376620331187) (lf 136353266909228) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1098997070428668052) (lf 1098983324385181746) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 114852675792889672658419772) (lf 8707754996888236507156) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537312403) (lf 9297969740255699828752) (lf 10537312403) (lf 10537312403)) (node (lf 33539064438813) (lf 7896107283534492270646) (lf 33539064438813) (lf 33539064438813)) (node (lf 778327) (lf 115455701016658) (lf 778327) (lf 778327)) (node (lf 3293449) (lf 8707709977384637136946) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 7527109335172172431384) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369609413) (lf 1135043458961997896) (lf 15369609413) (lf 15369609413)) (node (lf 1941613) (lf 118753161838600) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 8707755018878469062716) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 102266259726474) (lf 1117004868243521564) (lf 102266259726474) (lf 102266259726474)) (node (lf 16040714443) (lf 860290892853379092) (lf 16040714443) (lf 16040714443)) (node (lf 136905641205941) (lf 891789698207891468) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5301985295) (lf 1080976073842098252) (lf 5301985295) (lf 5301985295)) (node (lf 12685058227) (lf 7527172397661583638574) (lf 12685058227) (lf 12685058227)) (node (lf 1108004270019068102) (lf 882808887433527356) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1056887) (lf 97860293378086) (lf 1056887) (lf 1056887))) (node (node (lf 5838921751) (lf 1117004867438215184) (lf 5838921751) (lf 5838921751)) (node (lf 103916399665309) (lf 8043681238323460374586) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876163) (lf 134148203995228) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 882808885621522488) (lf 3293461) (lf 3293461))) (node (node (lf 6936696433977169445004) (lf 7600977376260437671960) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7896134315035445444742) (lf 1117024662808559694) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135039063399416036) (lf 107758314094600) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260743) (lf 7453376426261984362564) (lf 3260743) (lf 3260743)))) (node (node (node (lf 108861718642823) (lf 963877532305375248) (lf 108861718642823) (lf 108861718642823)) (node (lf 11142328850567594819598) (lf 927840484519739436) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1679505) (lf 1098959680724262932) (lf 1679505) (lf 1679505)) (node (lf 16577781943) (lf 81367618863124) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956877) (lf 7084234350616960499728) (lf 9731956877) (lf 9731956877)) (node (lf 135252682399922) (lf 9297996781644673400884) (lf 135252682399922) (lf 135252682399922)) (node (lf 136903762043081) (lf 909834889686761540) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023615) (lf 1062958370958917670) (lf 2023615) (lf 2023615))) (node (node (lf 31337759285257) (lf 1116978479695626264) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581247) (lf 7896125303430559924288) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 76971988058120) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 108857825738808) (lf 3162407) (lf 3162407))) (node (node (lf 1319067) (lf 864776894657429532) (lf 1319067) (lf 1319067)) (node (lf 119310502125765) (lf 105015977410568) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911023) (lf 129749620588552) (lf 16040911023) (lf 16040911023)) (node (lf 3277139) (lf 1098986069003403332) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11476770955) (lf 918820090991108124) (lf 11476770955) (lf 11476770955)) (node (lf 32439150206995) (lf 918839882200645676) (lf 32439150206995) (lf 32439150206995)) (node (lf 14430134419) (lf 972882534281707562) (lf 14430134419) (lf 14430134419)) (node (lf 8255135803) (lf 1062930883168108564) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 819734300642869264) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 9298077846437966217268) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407790235) (lf 108858631249990) (lf 138003407790235) (lf 138003407790235)) (node (lf 3162371) (lf 7305793452179133595690) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 7379481339386699038744) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 8855355999663247949896) (lf 614467) (lf 614467)) (node (lf 1621353597059760200) (lf 93462246801416) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3522863) (lf 1098997064119550008) (lf 3522863) (lf 3522863))) (node (node (lf 4362346521) (lf 7527082315773431414812) (lf 4362346521) (lf 4362346521)) (node (lf 129207314800843) (lf 134148203995144) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 7969759128750899150860) (lf 1990771) (lf 1990771)) (node (lf 3318163) (lf 111057654480970) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 9298023790048298139676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980237) (lf 76972794044428) (lf 13758980237) (lf 13758980237)) (node (lf 1675403390463279156) (lf 7969840193544191967244) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 112710479093899) (lf 927848738507571264) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 136355548889132) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 107758515421240) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067245757) (lf 9002920916466635718676) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537345173) (lf 1116994971833417744) (lf 10537345173) (lf 10537345173)) (node (lf 35738221977629) (lf 7896125297933001785398) (lf 35738221977629) (lf 35738221977629)) (node (lf 17181638816) (lf 1098993765584724050) (lf 17181638816) (lf 17181638816)) (node (lf 3293453) (lf 891810588928819250) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569877) (lf 9297996766251510611992) (lf 51131384569877) (lf 51131384569877)) (node (lf 47834058006599) (lf 8043744298613848326220) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930661) (lf 134148203675656) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506497) (lf 945859282820808764) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 1053944579064422538) (lf 1117005967755165724) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131405532717255) (lf 909808494965243924) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549813) (lf 909804096717406220) (lf 16980549813) (lf 16980549813))) (node (node (lf 11745222795) (lf 1080977173353726030) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573461) (lf 1117004869451481134) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108003719927611542) (lf 972882535489667132) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007711) (lf 118753161838630) (lf 1007711) (lf 1007711))) (node (node (lf 14429659287) (lf 1117012564019724304) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472885) (lf 1117004870256787514) (lf 139101174472885) (lf 139101174472885)) (node (lf 1990891) (lf 134148204068959) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 103360267518008) (lf 3490073) (lf 3490073))) (node (node (lf 846763051944411276) (lf 9298077831044803428376) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1646665) (lf 1117024663345430614) (lf 1646665) (lf 1646665)) (node (lf 1135039063399366860) (lf 945864778902454280) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3195211) (lf 8707755023276515573828) (lf 3195211) (lf 3195211)))) (node (node (node (lf 40133852274697) (lf 702645109250031640) (lf 40133852274697) (lf 40133852274697)) (node (lf 1071961176664260750) (lf 837769590141796396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1080977173958426768) (lf 105015977410598) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 141303956283609) (lf 9002776801278559600660) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1204243) (lf 8855121781696298680336) (lf 1204243) (lf 1204243)) (node (lf 31339772813337) (lf 7896071253637961613364) (lf 31339772813337) (lf 31339772813337)) (node (lf 16711885001) (lf 972885278027612228) (lf 16711885001) (lf 16711885001)) (node (lf 8658067521) (lf 846770192461004842) (lf 8658067521) (lf 8658067521))) (node (node (lf 84626873552489231146975240) (lf 819738698689380376) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1581121) (lf 9298077853035035983936) (lf 1581121) (lf 1581121)) (node (lf 1876165) (lf 81367618715656) (lf 1876165) (lf 1876165)) (node (lf 3309863) (lf 945866977925742648) (lf 3309863) (lf 3309863))) (node (node (lf 1269911) (lf 963856087935975452) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 108864469516296) (lf 1663051) (lf 1663051)) (node (lf 62129856946281) (lf 6936642381429482881036) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424599) (lf 909835983359918150) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11476885643) (lf 136352529350684) (lf 11476885643) (lf 11476885643)) (node (lf 92487031319406406334308386) (lf 918844280247222316) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16443449555) (lf 1062954526829281322) (lf 16443449555) (lf 16443449555)) (node (lf 16980598971) (lf 7453331363877431509012) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161436819) (lf 1080943082922672144) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 1117010367412355124) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 137453651968154) (lf 972888583004946506) (lf 137453651968154) (lf 137453651968154)) (node (lf 3227907) (lf 8707836073776157229098) (lf 3227907) (lf 3227907))) (node (node (lf 6107389979) (lf 6862999526919656341528) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 8043708267617806041160) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 93465468026888) (lf 7315742763) (lf 7315742763)) (node (lf 3326259) (lf 129749620686904) (lf 3326259) (lf 3326259))) (node (node (lf 1319069) (lf 1116991674103791644) (lf 1319069) (lf 1319069)) (node (lf 8634004080183119200394) (lf 765688908842614796) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7718199347) (lf 7969795157547918180364) (lf 7718199347) (lf 7718199347)) (node (lf 3228003) (lf 115455700992082) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (node (lf 25841543503883) (lf 8043681221830785957916) (lf 25841543503883) (lf 25841543503883)) (node (lf 13758931085) (lf 1098955282677751820) (lf 13758931085) (lf 13758931085)) (node (lf 16712114419) (lf 9002857861673805905932) (lf 16712114419) (lf 16712114419))) (node (node (lf 7526974222789667537028) (lf 918844288233209928) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64325524299827) (lf 1116991675311751214) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311441748167) (lf 12818546744) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224653501) (lf 9002983966861419020308) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10537312389) (lf 9298023783451228373008) (lf 10537312389) (lf 10537312389)) (node (lf 68723839311901) (lf 1117005969499996214) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 118754235899992) (lf 942183) (lf 942183)) (node (lf 3440913) (lf 945853784457363506) (lf 3440913) (lf 3440913))) (node (node (lf 85837127663781805736280076) (lf 1116998270905221144) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98530627489893313900199942) (lf 1117024662674341964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129722466349) (lf 945859281344233480) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195205) (lf 972880880585080892) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 59927477723149) (lf 1135043456009207836) (lf 59927477723149) (lf 59927477723149)) (node (lf 16174932173) (lf 972858889748545556) (lf 16174932173) (lf 16174932173)) (node (lf 7986667575) (lf 972854492306014220) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 1080983770423492698) (lf 1187857) (lf 1187857)) (node (lf 1098981675319574676) (lf 1135043457217167406) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1549287205854838808) (lf 105015977771068) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2105595) (lf 882808885621522470) (lf 2105595) (lf 2105595))) (node (node (lf 14429642887) (lf 6420169582758764707864) (lf 14429642887) (lf 14429642887)) (node (lf 1135012671898730676) (lf 1117024661466382394) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1876069) (lf 76968364179464) (lf 1876069) (lf 1876069)) (node (lf 3473693) (lf 891820483057057848) (lf 3473693) (lf 3473693))) (node (node (lf 778273) (lf 1117012564556595224) (lf 778273) (lf 778273)) (node (lf 57730333745223) (lf 105013292728328) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584210991) (lf 1062958370958917640) (lf 7584210991) (lf 7584210991)) (node (lf 3342667) (lf 8707773037675025088580) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205143286557491204) (lf 900827138058944536) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16174817455) (lf 136351656099884) (lf 16174817455) (lf 16174817455)) (node (lf 63227757748243) (lf 129755190755366) (lf 63227757748243) (lf 63227757748243)) (node (lf 136905708437720) (lf 846758097833099284) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5570207763) (lf 6641530507245635469328) (lf 5570207763) (lf 5570207763)) (node (lf 1405158271937314840) (lf 7527172400960118521908) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 16711884953) (lf 1062957277017636932) (lf 16711884953) (lf 16711884953)) (node (lf 2105597) (lf 93464662835242) (lf 2105597) (lf 2105597))) (node (node (lf 119307280507029) (lf 918817891967926296) (lf 119307280507029) (lf 119307280507029)) (node (lf 11806492703664705601568) (lf 8043744292016778559552) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6912794663) (lf 81370034634760) (lf 6912794663) (lf 6912794663)) (node (lf 3309867) (lf 1098989367538040888) (lf 3309867) (lf 3309867))) (node (node (lf 1564823) (lf 7379481341585722294300) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385855918146) (lf 118760074313736) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1657395039200723048) (lf 9002677717688710758412) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3277145) (lf 972886378143219782) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1155085) (lf 131954482479148) (lf 1155085) (lf 1155085)) (node (lf 100617462112403) (lf 136352864206892) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443400341) (lf 882810542271004722) (lf 16443400341) (lf 16443400341)) (node (lf 16846250171) (lf 846758100785922068) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182836931263069331474) (lf 1116988374763552784) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1548349) (lf 9298239976024551850036) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 111057654505546) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293443) (lf 97862709346354) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 8855247886883911794712) (lf 14698127515) (lf 14698127515)) (node (lf 11953940561512800755778) (lf 8043744296414825070664) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906726091) (lf 972875381952888840) (lf 15906726091) (lf 15906726091)) (node (lf 3506487) (lf 7453367414664683094076) (lf 3506487) (lf 3506487))) (node (node (lf 1319057) (lf 7527091322972686172188) (lf 1319057) (lf 1319057)) (node (lf 51132458688581) (lf 846753702135431180) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443662547) (lf 846753699786588172) (lf 16443662547) (lf 16443662547)) (node (lf 3178857) (lf 129749620686940) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p29681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x145a880c6750d4d1d0e3cd8742a1ff07e40b150fd8cee0bda87dc22b05ed170e2e285c30a7943e61a98135059943de87b90f9032e066469e50f99abe064c6a750f79ab2351c0ca8da2a1eb1b0436386a2a1e70dac01b810121660e12878c37906e6123a877ca69142a282c18189da874f19341d384b4a1db267c4ca830312c9437e1ea842d076929a686f8a73060a29a2875c03920a943a626e81fb21cf1b7c28b42f986a20be2872c1cf03ae058a871c4dd03f6145a870d0e103e6075c0d94279840e09e2870c1f302c5437e187831b1651437633b82f88f531b743d450db8dc20d9a820c559008e15bc3b3c05f0e1f201c2fac7ef0e1d15768208766858f15742fa82c70a4e086438287fc85f70d4417d50d986a219dc17d50d782fa06d286ac58b00f608d2869c555056a083a865d0cb219943462a2856ea19f173c2e5853ca19b081403182249fbf248450c808514ed3ec67ef8fc307863ec2837c23d20dd3f7e1e483bd1fbd38de4a788d9010a2592713ce2702aa05446ea4e279c12053c6ec4e239c4638dc71384011c8d38de7118e3707fe38aa71dc3c90a8a0e1271bc4051c4738ec71b840b1c45432e8198712958b2c248658ac505b22b6a865cb091301432601f8124a18f1b1c35f8660a18b101c2018fc8a18700d41c350c1839e075c0b250bf86a217f430082f6a17b08140348224870f15241c3506f881e15242bb836b040a018c01a906e8f4b1fbc3d250bb839e075c0b550b98aaa18e2397c7ef0e5d42de01d820ea16b15343508638a1671e9c398c78d0e6142c6205840d1aa51a0e29885330d0542be36586c904ad42b61a786ed04020d9a855c6e10d5142a62df834d01560932853c5bf0b3a1772852c6d706b9428e2a386890b4d428684186db0da5427e0a88100a13b095c03a80bb07ed05b6418877082d305a40e8816ca13703dc23942c986960b2284cc6fd0f3d425e0188382a12b0dd402580bb0769424e03883f4a12305fc0bd83f4a11f04ec014817903c5423641f87668e7720dc39d5087826e05aa842d0410f81420e33986710a79029e2c185d28147028c00b80a6a0e7161c1f986790a7941c60e180c8a0db19d4354506780e20fe2238c67908e213d2407c57f0b6120061a8867f0f53170c36941b98c1603dc14841b7836e073c0dc475b8a4e42142d347098abe01241d146fd90661c22021c0431ed51bd606980a08de31e741c240438a7e363c37880431eb215447b685571e860f241b7840107061e7c37a88010e423ada331c59d150d197e33186c10cbd1bc601886f080871d6c297852b00860dac1b68f431e9a104c21683f68df31b74351404380861bc62ab8f4280871d6c6c7852f0a560f24407879d0de21ea4021907107f5010e2aa837b0926419c1fe84e31ed215547b7875b1b1e0f2440787a30dfa20a43d086f90fce1e7c37a87090f3a1bc43e4804301ae420c07684691ec1010e6c785551ede14fc2978551007e3db4014868700861424836805f031a0514092506d852e0acc30c90698be63bf2833c75b1b1e0f24407879d0de21ea4297852b20e20fda407c53f07091d6e6c7853f00e2382401685571e860dac1e4838520ce1e8437c880f0f3a1bc43f9875b0aae3d0c1b580711c1201ec76e9069040a018401185551ede41cc2bb908720da3bf2845c6870822169a844d0390f39421e29f852d0b4e089434482e11e6a0abc149437f86d60dfa842c80b10621fca841c5f10be63d8407b8efca1031a1c30c507f831a040a83ec36b070d41ee04e81a30352078a83cc7a120ef20b440750758d121862839c401081e3d640388e08a0e3109c2168f4d0ab2011c1d0506f844a1d6c378879d070d41b6103853f0be6149c2ad8eb6a0d719440a082d0a0d308f4833c5511ed91ed63da88310f3941962a58037070d418e06f8102a0c319440a084b2a0bf0dc42f880df08d1417634880cb106a20dc38e472d902e1cb282dc7b510621c4a82cc03d0725415e33a84f4a0ab01bc04e505386ee162c03d83f6a0a3397c15d8e70a09f0aec1578e5ca08b0dcc20f83d30725001e00380052089413607480e703c5412e3b88831104940d62b7874fa06a1d3a824c373079a10b41c9852b07ed1ab62e884388d571aac35f86aca08f0adc80b50458be609e23acc13502c51c163828758a0871d5c3d8c7ef0f61408e811875aa08320fc40c47518ea220cc3db503f90621ed281ec2bd2077155410750398de21ea281bc7a9206b20c43ff503390621d6a818c13703c51e1e3828786a05f1ffc41290288f9f1bf43e7502d8ab20e82815c6f5100140a62b7851f0c211dce37e87728f571bd43d550278f7220b43e650258f6a408e418880a8f7b20cc3a847018e021ef2810c8310e9d1d76416875c8e43156c2b745b7903a1c8209dc13b027e00a22d9c5b70a5616ca099c13d027200a2098c133026200a280fc675203b05fc27a501b8156032a1afc34706bd2c2680d8b0905ae267a80dc2d505b6262280cc3b308760ed280bc0eb202b1804148501383a2075c0da5011a0223d142018f5aa023101c2068f40a01f05ec0bf83f8a01b40347ae840f1e81403620484031e91402e2078f7ea013074c0ec81b49c33386470e840d1f493866207840b1c3136e61dd83c9078a36e2803c15513690e061b58380a00b4014720840d1ff54016207840b1c79) (ReplayFast.packedGroup 6 0x13ec30780bb06aa2bec0bf81e3093a260489b805708862b9289bd16d15b607c417f8afd22621e5c391916915da03340448a52893b049c26a9137022e04dc03f848d15ee110c066845915ca0f0c24e516d95fa45c4580516995fa456c17f91690672113c56d890d0db207c48bc5169a2d2113c486516996022bf48ad82ff22d207c48b68adaa2d32bf458086d505fe294c8b48adb22f3413c898516995fa456c17f832b22d1455602b80caa09f1e543fe87970f8a1c8c21e9155209d45de86a91758176095a8b9c11702d145c68ad82ff22db0cac5299169959a431412c8a9ea2b745b457e8267121a097454f80ab13ee099456d81eb22b60cf4529808505fe454406486b10e361f042268aed22d2111c57951698cee45a28b6c9f705fe45b4486825b04c6113c5298a9f15b62bb42cf916f8b7e452a8b6c9f703d2456c36f82ff22da430c56d516da2b627dc12c832d14a62a7c566916b810a458a8a5c6d9229545a621483d707b2451c57d51678e661c7a8b2c1c32299458e055821d019242a48b0d08d0e35457e09982d2a2bb02bc21550c3a2661e543fe87970f8a1c8c36c81eb218645545768087229a02b4579844315ca015c8528980a2b727dc5808a53068a098c12c8265121a2a7c57e81e9010a02ac2df86d522b3167484044f98d0213e28abc63f025e126a88fc5bd223d4556225843d15ca2bcc2de85df815a10ac1e185dea2a714b41485151815645328a7c039013d45361af912d01910a2e33d818105160bf28a5d133229343ec2ee5147831213da8a2c73b0e8d450e34987438e8620ea8a0c13505a544fe896835ea27b1b5c1af513b82fe13da89cc5bd15e544de0f9811703614316335883d0b7e087440c908d0f124314126513583121a0427b45e18d9a12d22edc5e10d62176a899c1eb22631b641af512f8d261ad42ee512d8e461e5a895c35f2253091c3b2c7650f29449e2668af6a24b16ac891c6330d45448637787290201447e0568428a23b1ff42ef511b8bba167c52951198cea13da887c5bd072e10aa87dc7991041437e377879c8e6f1cdc3cb50c583860ba2861c0cb019a02b40438af3087a2bb283dd07b0195429e3e0871aa14b07ec84fc4d50a2d4276066873f8b6e1cfa84bc7cf0f45422e37f8748a0e341c40cf50818192177483dc725104141ce2a5910ea09f2bcc824c0ad0195410607b860b05251bc62a586f0a05f00e483d502d86ee437a814c54320510b1e10182c6a0330f0c8204e3b86ee4272420c543205d20fe017909e907b1b5485348378a8e420241ac547211520ce1aa90fa90631024862482f881e430a416c0311c751ea633987a890530d1c852438786d60e1a411c36b212d20761b6902c90370ddc83948178572413a3f8c413209109d6103827486c30d1c1b0424d869a0932112c2050449089e10282268447081411143e786de0f9a3f7c1f120350e761b6839c87470db41d142198406086210bc203042d093e1a6824e87c70dbc1f142e586920b9213dc20704f509de103827686bb0d1c1ae435b868e0d6a1acc34706b11f8e1ba901887070dac1c1479b806e0e02233c37108cd0e7e1b6839e87430db41d043a586da0e92231c37108c511961b884648853144421447278f361c9a3ccc79b0f311dbe3cd876e8e4b1e6c39241cd8fe207323a0c7f10e811f163f887c48f1b1fc43f147238fe21c8a39bc7f10e6d004e3c680128e331e3438c47118f1a1c423bbc78d0eed1bfe3f786fe8fd71fbc3f547e18fde1f8238bc7ef0e2d1f463f787d08ffb207440d4765903a1d922fcc82f0bf11de641787788faf20bc3eb40e5906e03923fdc83710691e2e41b878a8ec720dc3b147f7907e1fda381c83f0e051f5641f87d48f8320fc3e04789907e1e223bdc83f0ef51fe640b88288fd3205c3f447df902e1f7a3c1c8170f051f9e41687e68f7320b43dc4715905a1c523eec8330fb91d36418874c8ddf20c437747c990621f2235ec8410d791fde41e86bc8bf3208c2fc45278ff2149a3fac7f70a4d1fce3fa85268e9b1fcc293474b8ffa149a3a4c7fb0a4d07363a581cc8e8b1d240e647278e9a0732381c7450399039639380e480271c0c00946ff8dfe004a37dc6fb00251bde37b80128de71bcc00946ef8dde004a173c34905cd0ba61a482e889d7143427544998a1e126224ec50f0939126e287849a8857144421543e186de0f821f2c36f07c90f7e1b783de88d30dc423450fd86a243f286dc34f21b543761a890dca17b15e485e50af817242ba848c3772121424e1bb9092a137182c84d506786ee419a832c36b20c9445e0fb85168e130db4384505986e64162822c03d2089095e1aa825687270dcc1c943fb86ee0fea1fac37707e90fce1bb83f2859f0d4c16742d386a60b4a17ec35105f90bde1a882f685eb0d4417a447386f211ca1d9c37507650b361a982cc85a30d4c16843b586ea0ed21d8c37507610eb61ba83ac875f0dd41d743f786ee0fda1fcc37707f10d9e1a78366a01f0ddc807506b86a641aa399c82f0e6544566f08ebb047a3aaa3a3c7470399444e01b83848fb342cc1c247718ee220c441286168eff1dfc3f887d88efb20bc3be511189b205a2887c617070a44363d2882a9d5b3b24756823d1bc5442e128807304654426397882aa20f07ec26e816aa20b02e405b8028870b0dac1c2510389a2)) (q (ReplayFast.packedGroup 6 0x62434084f4a3c71b6c314865ca3c31b9432e51df8dca445a8eed12d06c1476e3728516a28714048a151d9884216ca8a1c3132285475e099802904fe0b428eac5bd0bb9474e6ca81511cdd3fc60cb81991bb13eee71188311f76103c7f851d181ea03c40f14fed9fda39042018fc4a39f167c2cd8a9aa00b11ac2574fc1a00a3f0258bc12902562c5a8e6c1c102b1456e36b866909f6456a8e5c35102fa078a8e4c17d05f5471e02b8a9ea31b04bc8c651c58566462a8e0c2e923820d7a8e1c2e923831e2c3c851bf80de46f2580cb01070546f62c08232a0e307dc86b411b83d21c8c3a090708217042c08d80288e8b1d1406451bb88d612ca84ed09d033546e60228218a36f015c0ae51b58b1208d28d9c0fb03ce0672349c6690d2546c609c82cca0f702ac83d883ca35f05e408781b0a35b12ec5a451ab81d60a328d4c1410969469605680ab157146662398490a32f0de41bb84f2a153087485441c7838e032a8c6c63f05910fb61f69181830e13da8bfc16b02d2046c098517d803e04928b8c6d503d216748b6c0852101449e89387c2a14f1c9c3e34743a14e032a39fc0cb0e7e06720cfc743033d450e0b8866b2286067a8a3c0450ab6422a89cc0390139446e81587f2a187024484fc7190f4d413e35a8692a02f1ee437b4b018ade2bf6815879e95f71b2c3544af78e661e4c1b04af38ac60eca576c233045e162c8a34adb8aa2083a529c35f13ef067c4c0c7410f2d243605680c89043166c8c4449d921a11544868afd0892113c5798aed0b7a463456d86d9093a26043e088192235127648680d315fa463456d86d908922bcc2de844f15da07fc24e8a530b3e1774410879922620c6c181919713ed26068c68adb03de26040f589f7037a2bf4486844915e616f42278aed22da10ac2148af7072a0f5c1ec84cd026e2bec25a817f0d8e13da566c17902f600a254fc12902b9243648690c3153e11342f685eb088e2bb45798acd03e24692566c0ad093a294c04480c90e361f041328adb23362c04354917d0cee1ac4566830322e12b960bf81b4953f430c0fb890d153e07c40f68adb13021bb484f4a9f95fa2a7c36c917f15b52a7e8278aed15fa430c0fb890d093a294c044859f23122a7c80b81c7015a2bcc2218ae504b22b6c89c86df0a2e12e48c0898100ae033438f85b70e661e540ac913101f20c0c0d9817d159946060fb86df213d44e64868afd209e2bb452980890b3e462454f9017015a2bcc2218ae504b22b6c86181f7093a2c042d9831d06be3e943cb879509f61c8c3fe8afb019a176c0bf83cb079206cc7d084831f11405e4868afd209e2bb452980890b3e462454f913906aa430c0fb849d210246042dc8b0104b21b7c56d917106062b340be90dd0cee06cc0f186a70da60b2c80b5181921a2bf48278aed14a602242cf9189153e466c12c8ada8e8b16dc3a2504f95fa127482786d9230145fe12c91a8a09f243424e904f03e24602827c90d15fa430c0fb849d209e294c8d4825915b644c48cc917ea35312748d3d0ad04d146961328adaa3471b0416951a18d821b1c354519f8b4e467638c8814a3371b5c18e9170a3331b6424e904f084244c4181831d159a2c048c7c6df231d465e86b8acca27302a405d91392101465632486d2a327170421446058c0a1b4a8c8c5c10499462e01f820ea30f00d4049517fa1ae0c0c56650c3921a27dc8bf8aed218617b42f5844715e6461c12e8a9ea30f07a404380ad019216dc3ca871b0f8212742e0842907b22bec1328adb227a41b458050c3921a27dc8bf8aed010e07a424e8afd230e140427e8b0115f61b7c33a86a90d4e163c8c590c3153d462e1a680ab2312032435986d90e362b6c10085170986135423b8af7130213d4095816f0e05461e57e890d13ee45fc8c58b010dbe461c861c25915b6294c18d90c2a30f45fc8c58b010dbe2bf448689f715da021c0f4849d153e02ac064871d0e76463456d86d9230e4624566858f231f19dc354518d893a42b2881c6df2205462e5768afd0b361a1448689f7010e127452980a30b660c9c70e5189815616fc840518782e20c140cf513d863e44f28c2d0a70191460e05580c8a2ff27dc486849d22fe46068568adaa2ff113457e81e90db2413c898831b14a542ae33b90aaa2531604118449d893a099c89451798dae456a894d1291219456e1af86930ff61e42894d12915b607c424e915b089a111c5768af3015a45e435886d71602294c04480c90e361f048bec42907ae0f6457d917b8cea44ea8bcc2ff22522b6c24e844d15da111c57980ad14a645c60f88089229945a60898107005144de10e82e8a253099424e51278fae126a24ec49d121a45a4576915b03ee2bf417f912915b61b6489b86df14a6145c2cf844915e616f42ee881f10421f143cc9131037a07bc8b69127130144de57e912915b61b6424e890d22d22bb48ad81f705fe2c042cd91370bba207c41087c50f3244c40de81ef1302421c57b916d88a61124572910f15e5421e2669086a26f2bf424e890d0b7e096c54f5129893a098c486449da2d22bb457e915b05fe127419c8adb14a607c42cf8089225244c2123c763048d12768b48aed22b607dc57e82ff16021b542cd916d15b607c489887930f2e1e443ca87d70e461fec3fe85dd0bb61ae435a85bd0b7e1a4c3478af3153e) (ReplayFast.packedGroup 6 0x15641e180470741418e1549075032620ac3979062a19b15dc11e90cca4d30f0c7f052678ab646e290ac559078615ba379c7bd0de5481620483e2a1e71cc408050ed881e0e0a838c52b0a5210b41d88d39803a0fda68ac33320e1344689e8d0d8e061e3a66fc1eb14a532a606980a2994b0b0c6524c6d81c617dc2344c4d82a2017a623c307149130e63fc8810985f0c7c5354c2588160e1a60ec4e508d1304638287a6981318dc1a04bfd8dde1ca25f8c6cb0d8a1a9a2c9c35106a6164c534c28d051e0064296820e8b273074157829714d230648d5926917860a7c10185931802334c6568bf506e217c483a8c65104a15dc3a6855b19b5164e14b829f04060dac2c98c3917e230bc2f88bf50d12309430c8577104a1d342ad8c428b271b142c786cb0d4a0a5c36785931a1a2ff45fa865b18ea32fc11d868915352ff601b8bfd20ea20ac3979063032e30422c9c6c50b1e1b2c3528297053e080c367855b0cb6164c2f88c09196a2fd43448c6d04762a6a2c9c36b0c2e209441588270e9a1e9481590650b2615aa60ec297183246ac9349215189a32a468a8d3517da053c8764a69983229a460e8c611a7130661a8835324cd29a68d5926917860d4436286cf069e183c66f90f3188e3064688803701be17c465282a7240a0abc661865b14d148161a88353051e14b485b50f3a356318487951ab86a20d4c15991aaa1e743cc1579212a1e707540ed8bfd035e183c1a886c50d9e0d3c90250ed879243ca534ca690c2e44240814cdf8c1e077c1a886c503aa1b3c1a78c0119be154490791c5055e30c46568c950cb62f4c0b1814f21d949a693485430a96336a934c35106a648542a28d3524cf180415a828ea42b09ac90a82b519c5499600c80230141498e00e80a0a4c30ff4051525fa0fa41e42d2525d8f4a41f268ac0d71a29496e2878466a4b301140a78058a0eb17c483a50818b36420292bc0190046034c04f52558c021242900c41b2401494e069924ca4a315dc41a524f89ca0f92926c355069e09a2925c05d0e1e15b2924c06507c5491e9238031005a3002923cbd3006a2eea922c5590ad9332e5e983c319954826904875f0e2e482a477c2d911dd345606f835106a62f0c14a86011a29490e031806518ca489c667524180620e1484c805c98570374615523f8f621d2291ed03924771e741c250d18f3e40ac86852398e22017a5ebc3bb07922f5a91bc5310b5948d629485310b6148ce2f991f6a4631b1436786310cb548be023805ea45b14dc31c522b808e053c02f521586a20d4c671921518fd48a60318090a44f0d441aa82378b1601ec11b52258be6446e88d856ea44315dc3a64b1b936a488458d52238a620fda910c2d916a920fe90f9109107d487e2a182a123e948761d1851f08cd486e3e787aea433150c80c5217a0722072900c57f20cd31861aa834f0bd6034c1344c5f9302067262ec15500bd315e216905298ab15641ce4c5380d215e41f24c5180ca024a610c31314c52f0e1a8835312ef03dc305829492db15fc2d6495988460e4a14fc97717ea314462a829f06a21b141a986cf069e256461082bd05660ae432d8c5318ae43bc1718b03022a2ca416c90ec92b325dc5fa8c5118aa0a7c0ef835103aa0d3c07c896d18ba0ad415d8c5318ae0b8c5e18163029e256418e90ed0c56265a62ec0f912ee2fd46288c5503be0d4436281d50d9e0d5432d8bc302c6053c4b98965043a26524b6c0f912ee2fd46288c5503be0d440ea8355069e2f0c0b1814f131625b410e895a97eb0d441aa91fe92ef315414f81df0d8a0754367834f18be0ae415d8c2112ee196c5e18163029e267a4bbcc5d17ea0a7c62f82b9184200cc15d8c61055e314c62a82970a8625da62fcbf5053e0d440ea81db069e315c62f9201057a30840d78193139a273c18390ef0c562772900cc5706a21b140ea81db0d9e0d3c90081af240b196c877520197ea317c62a829f0d8a1b3c32d8351069e43bc900811512c9317e11f823918bd48061a9834f224729cc16c8a5e98bf317c628903b86a20d5489449778be603744bb877104f125de16c81012212185a4aac557216d0a7e14f8c212076315c90b81df06a207541a78bc302c631540a7897912ee0c0c4aa503b853e40ec1a881d503b60d3c90092050d961b1489190b6a42f0d441a99216a07730841a883532426315c81d921785520a746308c53242b1804147503ba41e2fd4610921318ae064c0ea81db035e0d3c81d89eaa427483c908c35103aa076c1a79204a077483c1a881d503b6315c81d81af13d20c0c4e4520f8aa242da81dc351060a0c6c523429fa0760d4c1a891ab18a600fc36586c506aa0d3c107852b0aa208c462f8c51053e4836351833e853f163c63086cb06a21b1462b86a5053e1a241718acea417018c049503b807e40ea904c2e30aee4332903c3c7070948160d8833ca40727ac4f4830713f148061a8834f067d47fe037822ea3fb0f0c2ac91fb808e0e8a8fcc3bb0ab24342561cac312f60b6456851f78ff2185a8fac5f30c2d47ce2df85dca3e30c64414477b8ef62b441838aca8ef70c3418c8b2485930c1c097863f04da0b5416488290ef61e3a8f7c6d9229b07c48a646058c1218128f6c6230c66433a8f5c1fb026e145c36084b4a32702bc8c951e9878a43428f3c0450062017c84c8380a3cb))) (q (q (ReplayFast.packedGroup 6 0x11b426193c0a7a3276418f8a98a6d33e4c9b48f88a79f006c01280a4a6070b6c98153cd864a273a9e5c62123c14f268f69338a78f3db47a1840f1c114c0e0f780fb062e4c0a9e2c281059d4f0e36186cd0c42196a9e0c4b3095e04fc1d84a5b94da0b6452d53bf86f20dd425753bd86f2182c29e53bb89ae1982440c8810a794ee609d84b49f5f36d47eb83c91f5d4ede2088e24a24f04bc89342e58cd60b92893c3970c7e449a9dac2eb04614ece04389d0893304bc24c53b1889616ca9d7c6c30d9a196a9d6c32d066e0a4a9d5c1cf09e9449e893842aa7530c6c7c146af8d5e4dea590c2d916413ec60eb84f69b5b3ec46d653a7a09a050a9d2c0f303c54e8e25d8a92948b0b6c16c8a44a01b40347078e01080238129d0c68d0d123dd29cfc55f07494e7620083869fb30f0c7ec539b82820b4a9c4c4cb0cc137b66a08ded078637c2719ce491c560eec7194fe79ba23f341de8fe6a503157c940482981e64e22349c1eb063e20a20cfc173033e1a4a0abc0fb02ad4e2e9c584f6a733130c88b539789aa4cf29cac4c326794e4e489849d05ae23629c8c49d16420b5c4e0526b856249aa9c7cf771b2a0f247a4538d8b3a167c5b94dc9a22e028a6dcc55b24da1d3e3a7856c9b5b37246dc8daca71706240bf8342a7130bb414952bf802a4afa9c3ca5f05aa29ca9c2c40110451ec63ab87b10e114e0e2048428a7031b0c366862f0cb54dfe1778234a6fb29542cd8a4ca6f70e5c24d53799c96376c1508df8a6ef03ac1484fb787860f247db53758e1e01729b9d1d108e54dc6018805d26df4264411536d8f4a46a29b5d36b06320c04535536b94c60c3453a4e159c2a10047095369880638729b3c06f01414d965448a67060e29ba5fecbfd02054d8e01883c9008a49b49b0d30f00b909ee2f980dd04f54a0e9418382a6bf037499746f186d61bc296bc20725ad4be62a292f8a6bb134c8ed5209847e48229adc5430c2d4bf603192fca5f7151c97d52cf806e4b3a831c54720c5471e0f691c6a18b0c44862515183e2454271dc3551c754c5e2a69316a65b00d496752ab8a8a4cb28f4c55b23d1332e01a92aa97af2f5c665535983e2460a111c23d04454d5e09e82d2a6ab0c6c89951eb899a47aa89ec1eb22792b960fb8ae4a6a707ec84348338cfe20ca417c36b105d20b61b5882ca5df134c8ef5207867e0d140be82fca3531514977422380c615dc1114ff58a96481a7eec65123513f6e7f58ff909ca3fd27e9cfdd1fb613947e95351809a0eba9a7c1d703a206c29a6c58307f54d2e2b083b0a693012c0f153478ab6085a9a2c6050525056e0f7815a8eff04bc31f82d504da12643bf918c90cb219429e52e583d607c40f788c68a130ffc27292e50a121f9c3e645df8b7a02b43cb87950e461f143fe85df01954d0e2e4853ca683167436a85dca67f02b42de842aa67b08043768516a67701bc11a53398d861b2435153378db6196299ac1f506cd4cce26b93318c62197a997c5f304f14cb61dd9112a6570544994c3891291307606f8c1ca64f17fc23953258c0218e2991c54d0b024c5a85ac54d216a1a8429b85ae8fa313943e8924ea6430a5c959531f8046006404e400180020e1298ec389014148ae017922aa6370a5c107531981a643aa98bc6a10b5d4c5600f8290a62718a41a253118dfa1caa987d0210e0d4c36022856f0e9e085a985c06f04654c2638887b292b3153c01e8958a60f1a142d9426184c20282910c2050a8248828a9c0eb0566454c8e2530585b64c0e0ad873706b94c060699054a5ff048405152fd8472066404945698b2215a297dc6870c214be61e291e915fa0e0a97bc36b24a241e441752f580460492979c0eb02494bc657e8384a13f41f484f80928e7f07a439f52ef8792208a976c3c921a14bae2c08234a14f429c214529b89ca0dbc92787bb0e021f3c3a4801108d106460c880c32536023a96bc36f25ca038c96b52e981d60a4a973c5810b5d4b962728c6ca5c71554970c2bb041d4b7e30080eb056e0a4a96ed20b213e0e1a96dd0390f92119c232851f07b20e7294dd29b00b94b66024855f07414b5e3e786faa5ab0a5c8c552d38be6152c1508616a5a310042ba87cd0f9e1ee43d183e500060e1a967c40320f94b362998290a5970a5c964c5570082083a928c23d24a14b1e29b8472a1e743cc3d352c580f6162c1fd52c38c020a4a960c03301be0dc4950882ea57f007404e52bda21a41f295dc581257317ac2d752b7a5224ad690781b0a567155485b52b185d60cfa957c2eb06794ab6948903d0d454aae206907ca5530404884d1090c314a9e09081b2a32302bc8c852a5a136124281ec03f20794a8e08a918aa54342cc07e529f897e4a763ee879ea5371c5438552998db216f40f8929786c2447688e8794a52b03b4239529381d6432284dc37921354a462a8918aa51f1544946c2b923154a2e2bf83f2a2cb1b7c88b4a538a02021c0f486d5063e459452952898d02062417d498b863e0c4c4c5525f8a92497a943c33121b94a163718660a5072bf42b652818092085a93fc5eb0b65493e0328407249d1f4629084688eeb1f443ba527da436118a93dc67509e149e62c085b4a4ef16042d852758afe0fda939c6110b3615a2938c58b07f149be0328409012149b62ad8045042d49ae1758292a40b01942ba9204a0eb) (ReplayFast.packedGroup 6 0x52bc0ca87bb29b31fa428254b9a9725302a6bc57f0a7953562358b92a9a700d4a5787b507055346288850d00d215e41f354cf854e4d6aa66d13526755296a5994a5297d532e3228658a993530466a54c78a1e12f220dc41b00e20282378cc5520721bc2a62c5110a1e13445ba54c38f5a40e43dc879d07c2000c1c154af8a221434a5754c18be214342878462a97f1434a5f50978a1a143c2f89097070d52fe3438502a12f425c23154bd8f9e52a2a5dc50f02a212fca5494b98f921f6aa5bd21b295152d63ef87aea9671444286857507bd3156288850f18a952c63ef84bea95f01941f054ada04e52a2a55c1950a0952a6286850f01be1192a53c3e1294b40fc3f254a383a212c2a50c047073d019e8198067044a05d4377549f8a9e10741c9549d8bee09e22b8c3cb0ae1526e2ba83e4a93300b402e54978ab64bb2871c6e521c50d6e057835aa4e30d4c32386d29de701ec9384eef86761aaa6b9ceef1de60f0c6b94e2f9c8a38bc1e18d4ea76702249d951b58c9a12d2303c2f12369180e30386030da512de32486d30c0e12da2fec1e703d2234a2fdc5fd0bf61b4aa4ac67705f9524e0f89491863a0d7a8b6c1e922d9523e0f8830306bd327664e81e2a38f190c320853c95ef07c416c8af7238d478e32291e2a3bb07c48ee44c78c8a131c32c505ba4de416c90251dda3ba032aa46c335266946de0f691b68e6f1cdc1b0548b89a64cf2a44c6db0d45521e15d92b2a5bb103c96e5485875a5074a41c5630da551f63bd947ca9031b9426f8516a183044c0838355220a078c0bd9168813302640fb84d5022e4302993c493264e122a025c04b075d430686081b0a8ff07c41af547d96960c0459a547b83e21b642ef835ea7ff08748a4435b8b82464c1ad824e8133135404c4131815a04568ee80c8813311340fb933d0a2e4594372841f012e026c04c811502ce51ec098502f84ae09a204cc6c5013105960b28a4b14da0c64540416582ca2b4418e8ae682cb0c541918b4a81334ffc04c8097013604c40b2902f020e441413453ff8a5e14ec31c93fea05f025c8178164a8f70de424554798b7a517289fd13f019921ee43d8028988f14a429885ae948f291c6238a54833f07a41938085033d51de2c383f2a8eb15f42d751c18402440a3c5c6370d550ba6181821d0db216fc174824d037a070c8e042e98ed242343c5878f05d206ec8985149a322464c1adc7c50ed9041636c914906b503fe082800501fd40be04c902ea4b300bc92c50638066418aa19c1ed286542e615a90b8a5270acc94953c58c964f129cdc647273545762e0915c9feb00c47fa54738ca24e6a853c511214d06460168190a69710cc9a5545594de51544e9547182ba51be39b8358a8db075c27a546ba0fa51a628194678fce1e82a32c1950206003c047546380e2106c052546183d643ee87d8360a8bf15d42bb8edaa83f5084a0f545da1f644c2a2dcd45079238022e9c5d32685352e6a583bb1aa143ee87d9444a7fb054490c52d1a5a231b27e1c5f10c3110de2a085491f85029e21b80a6a33f04c40b54fe19f8a3f847fe93fd1b953b3e02380451d9d41ce01b9072812315dc11e8063233e0242a2cd459141e29b41878b24a23b1b6488e9132a8b3516418d830514c951664e88303140d515e1048028a247448c4b24b2f82e605c45975455860a0c6c5335453861e2c9aa28c6370d45513e10e9190a7fb011c9fe43618db20d82718c3bd1c61513610585b0a897054472f54498c56196aa23d0fb22614f8687e93e121b9511636c85dca8870dd41b983d489d719a40b984ff09d5510650082d9129d50fea1f8307063e282aa1fca3f060a2d027dfc9c505b22c8a7ddc54d2649388e2c1842f07e520c67118fbb106210442068fbe923f247c1928902801b00341d1543d80920862a1dc121036d50e6268933ca86f074428b430d86160c3450b41a181f606829f8d3f116ad50d62668166a86707bc0f388e0a86315ec2d6542f893a247416d88d8a73f01249cf4913923a236416c891291d723ac18c831f11bd23ae4758317121d50b60768488a857410496f848aa8533d347b583bb1e85509e1858b288da31b449d2c0ef27495096016802f1bb12c865908b649d9b011c0228ecca847166c5aa51d7a6ae475aa10d421078a0f2c6cc54219f0e0f1c6d2541f9f3e3e0c1e48da0a83b15841d6541b83fe145a2e9c5290ba5506600e80150266013a587c12b02522c3a9dcd3bf2771505e1808317063228329fec54526e1260630093fc86bb1b645c541a1862e0d744c081a08ba714ac2e954158a924dc2a09c1eb062e0d744c0819aa8233f8c1de8fc6a173180485c540f80da01ac0f1540d802a005c05e540b80960ec2a04c07703c5501e26a93e8a80b0abc17e540389b24fa2a00c48b092617fc31c53ff86f20dcc24453fda77a123a9fdc3c91a994fe600e83b0a7ef05cc0e653f58b0a08c29f9c62526714fc627f8b50a7df16742cf8aeea7db134488b50558076415252cc2d714b14fae3e28796a7d304740b4435d83d60c5c1ae53e78a6614dc2e953e585b612729f1d3e313920c1452353e3862e0c044e653e1830a08ca9edd3db05a14f7e269863123c14f762658fdca7b7075c17e53d9807204929ebc57b0b5d4f560be832f04fa0be29e9c6c90d861a9a9a1c57b0b6117362e69342a783)) (q (ReplayFast.packedGroup 6 0x2c8c5efcf2317870f4c3094b23808e0f0424b921b08c92c0e78d90711e2d2a86398871101fa021c02d4a9f879a3c5a270c4e102d1279605681eb068e14441b092990f2e4fdc4f249fb83f604d40b549e58f2a1ff43cb87c50e461b640f891d50b7a02b42a08429019215d404280810b4e4094a4d481583e20c6c042913e8c2f0b6487d430d8476169c81190bc84e70b6454f4213a406505c1868a048423084c10892c904dd084e1098c8504e646ac61e4273842632145e180f918321232109c29f03aa076c0ef81e104e6327416186cf0d8a0af432e8d25042632dc36583531a321a9c3458b2284e7084c65b829f04061b2c1a886c503aa076c1a98355187a037468c81b3032e185c637823720762fd467b8d210d5230341b78065047e1a34019829d1406279413987128c2f0a7c0ef835103c207540ed835305c620544fd429d80ca0664203809284270a5c14f81df03c207540ed82bb0572349461e8c9d0be60374161932f02da2094a678d1c84230a7c0ef81e103aa076c1b582111a4240ec6378213006a018c30b8c3d053a0a5c5818c8501ba32745508bde9607185c1bd8b02853b185c1bd829d190a2c0e60c8bc3091d0a761088d21042601fc30b9211196e40ec63782e30c2e30f4109807f06a207540ed8cb7035e0a7230bc2130422348481d8c6f251e32dc11c91ab190a0b8c14f81df06a207840ea81db06a6341a109c2111a4240ec637837b053e077c1a881e10d8a07540ed83530d9e164c6428213196e0b8c30b903d193a19741618b028c2f0844690903b18de0dec2c98c85042632dc171829f03be0d440f081d503b60d4c61e8c9d02ce0b0c4c2814f17bd084e1bd82111a42303490794870572124a108c2131a4a084460c8c848423185c1088c6f042634942aa9209196e0aec85b5209853e077c1a881e103aa076c1a9823b05c6341e52b88158586327230bcc0d006a103c1088c6f042634942a48617031a205465b82e320dd20561a8834f05760cf230bc23d06a20d3c90592090e3232dc40a82bb29ee1a1419f421186aa0d4411b8cf7080215242c7837b06d60a7c101835317ea303401a80650c2e30f406e8d07084a34640ca89e113fe4cb410890de9a0f0d541a8823717ea185c0ea81db0361185e67b82131a4a346423f8d0709ca4b42109c54906d60d441a98355042631bc11b8cf70aea2fd46068035105e01943ce87a30ff2483461e8617052e0a841548c85196e0a3c29b93b48c2f15d414f8215190a2f0c68385f10c2d08560b682030be603743a686ef042a4cba906c29f040646ac64285f32419084e109840b1a31084e1098c850be61524913907d00622f7a913c5770a920dac14f82030f3a48363a6855b1a39084e2bb854906f60dac14f820323562f0c2c98c3d1a0e00d4031882f01be17c43ce86ef20661d34109822284db09b477c51cf8b3e25928e1d2c9084945ae3028294a1031b5484051218a5a16b2801c9c50a02253a671c4ad07692c8659089c0819b153497040c7818e06f40664cdf83ae0be266dc6d702e613fc66f4cd3815a47ba667c6770dbe345419984210d511d0e0568743267d32b6182913302e2470a3b4c7630ed132560228c7f8a8a0f249204c65847a3b92373c6e7266930c61178c0180e650225e9c6470cc12a9e0f4916a95472254014486190c200a2533d3e513692906071949c92d74e9c0f1496992d22a241838a6692d30c741818b38911b15242a2854b200521e68e78a970b422ee23b9c529076509fe13f82cc8de7134c32f46138082155c1c942778de6085a13ac6f324cd09ce10886ee84df0a7c4b58c7f19b62f4c64a855b008a0b0c10c87550ee609bc139827504ee03742f98c31207a338a139c273192a25ac63f829705364acc671426f84e62fd4632829f19b6156c4b58c7f192a0b0c5e9804504321d543b9826f05c632b4a438ce305364cba139c29f19b6156c4b58c7f192a0b0c5e9804504321d5c4b4820306a630049239243111a09bc37f836f10f2333c10e922718c909be14f8cdb0ab625ac63f8c9505862f4c022821920421ffc3aa87f912d21b141a986cf04de09cc06e8c31207a338c32d854314be184c862856a911b30049219247053e336c2ad896b18fe32541618bd3008a08643ab820306a21b141a986cf111a1bfc06e8c31207a196c581429d853a064c4f4496b954e32524b4c29f0d960d44362835306aa0d3c64a896b154e31fc1618aa314820c0c6568969251e0ae481e920c92d32f4c64a81df03aa0d4c1aa8c3102c6053c4b44aa7853e0d441a989770b2630648d58cd32486338c618837101be00cc1538bd31543080c022814f224125ae64a829f03be0d440ea835306aa0d3c5508aa705860b6463f896b2356058aa7ec0330326024aa7dc55b0ad953e63159336a9ef15dc2d3535b86fe44349ad54f58ab60b0c2b787ff204205b410c800b04f153ce10280630ddd53c624b91fca9df034c89c44698be211a2a76c17f29d707dc0d954e989a6145a316c0ab0e89187e316861f0a79061e1aa85cf0da5060e0c38182a9cf519c28254e5a9523352a71c54d0b59538633c853d07de13da41dc1890d020be23ccc83b0f320d7a0d0c2db0341537e81394aea9af0ddc2a694d68307060c01444f9831213e233cc6790cfa14f2a6ec54b1995486e90d839ea987144428694c2a9b7) (ReplayFast.packedGroup 6 0xdf4427402188a2111c092853b004e008429780250a7214d400d837506ee0da4098885910be218c2619197089a2194433886106fb0e5c1ec84fb1fa90da6223812506d20dcc1ba837706f204c426185b510e622cc42188a1089a465c0908057115622d427d8dc11b8e36ec6af8daf07ba0f6c22e845b07320e6c01b837d211516d61bb85b510da465c090844d1146227c1ec84fb1d2637040a78f5a8b6b0dcc1ba837700ae16d41cb8dab1b6a11346dd83ff116116d6092813109860ddc43a9197089a22ec45683d909f63702052c18d004a006c2da80a5089e02722dac5b50a5e14e495c837306ee21ae21288b08b6b06341fe852f0a720dcc1bb85b5279e20c231cc17d1e450496092837909720dcc245811d091214ec29781fb2902439c31c4125897221ac25c802706e6006c1bc848909160af4092486ba5de45944354cdb863e336a766c39722b9317e62f947e833b07ac0b9819c8d2319a436b86908ee3152c2f98771148138d632382ce9aff40fc3ce932c9ad705f417a4cdf9fda337c7dc84091c49337e200840f1c6904c61b983751b5a04c2454c3310d4d04c6098852f06e60de444891c50915224616782cd111f1b04a1b488584fa0b3c16686c719bd21ee6f2823f1d8504c69849443111e04c46c7852f1ad60b0c6bf91c5056a43c2098d443111e221498494430a5e14e41ba837706f204c443d85eb0b5e48244518fdb1fa646a42ac92ec90f714e41fe85eb289904c601280270042006ca21887b06e60ddc44888a502620ff42cf86f51fd904c6a21889106ea3b34442837306ee227c454813108492bf6a4b91a891530dcc1ba94151fc104c603f9443114a14bc012801b017e0274916885f03da22a4901884711421b6416c8130915302fc99e82689123009401380210036510c43d88850a5e0dd42ea826504ce22544248891113e22a404e922d10be0b647b58f4d0a8a46a457e924491530dcc1bb84249123009400d837707fa022405092d11c8122161b993091e860dcca2180270042009429c801b1152211c44a888510f608cc778821d11224e1619490ac9153510c01380210a5e00941b9801b10f622a442f816925460ae49c248a985b2223c45488a6a70b4ea443648a9804a009c010801b10f614bc29c83730c8e53e494288a90b5e22942ce8fc4a6df191c94253098a5e006c10752e18a924e12968c4011c694a669018886a4fb4dbc02f52738d8e1afc32e524789ca314a921c55f287948b69518168a44f0aec551d03d036d226e36386a4912b226c22a8aa31136113c29785390b622252551c0d31137211c13480210036009c012889b089a2a8a44dc89b0bd6225244dc3fd1135488e7f283bb1f91211e12d8846912b0dcc1bb8425106222528a2c129069645148d9521b89b64cf2435c53b0a5e0dcc1bc848b10d6122244ec1f50672436a423c259108d226e012801b014122660d6849091270484248484784ba211a435c1210c712176244848b0c6e0492423d203108e115c44e84db2885211e423886b0896224c02b885d03f6520444e489783f65202435c8471136480c44b80ad10d6032c225871b11261f048878899113a191426593be90d707a40f6886b01322172906c6df214948261bb837924f5480e2e8837506ee02ec21c51cb83ae07440d951ab9ee20f246c8519782fe465a89fcfc71b5e3ece1e18fb2a1a345848c850c3a50e19dc15b86a68d5b02ec3565071a58641040799056a047130c8734f2383ea0cd40d94f1f83e6472a78dc54d0b613c5e317865e9a03103c2018d008f67104c3d94f138af615f43694e5b8a5648b26c0c6cd0d861982692c61d0c4e14f2552c2d7154934861aa80b700f2078a68ec5630c8a0ed268cc82f006a430a683c53107f533de32284b2996f00dc1c140b5816a02c41fb4c9d8a9615147bc4c858a8a156c9414c6f857a0aec73d4c658be60a6ca7a47d98fb203fa62ec3c921a246a261ecf7b18ca3842606c04518b92a7e1248a9e88bf011c1b890390dde117c8fe4bdfa4fa47f2008c40f002210447894b03a76623ca550c0d7092a11ca54fd075208649b22c5c07b0b1608ca3f8d4b10f5d15a603a843107e90206984922e802310447938a9f0102104472d801109060efc79140118a82121c241847d1e523c8c78f84970ab20db42f887f10022002c1d187af20721eac3fc87ff0fe615a43084a9f881210441fe8a9f1e363c5c3d9d071085a0e4c00a801724460ec2040c3fd082210243d9801701022a7c58183928fe317c42ac8547092e119c3e587c92056209493940818f66005c20883fd0fe23ca42a9848108f60e4c6c08f2301023c7a3f8c4111b02104401983fd0c260f4c79193fd1e4d1ece0198409082230342988c6f0f6611ec23a8f1b1e523c8c0a887f1187a3c5a3f8c3cd190a1fc23d9c7b308223c7a3d9c41107fa2f7c6378c0d0a5614c4204841107fa02041c9801500b63c5c1d8842d1e35016e0a880df06e200cc02383c100b502060a880df06e200cc1db83cd1e2e011c02dc4971542149428f83a30f661cc4388801301fa020402d4aa182a2037c0198047092e119c55087d2990b005421683b098df10446c04c0d882236041fe84110812303478d8f1f07ee11ec7948475085a3c8c78b8151006630f690c8f26981b102420883fd01be3c6c1fc83f709c6109c2168d811e2e)))) (q (q (q (ReplayFast.packedGroup 6 0x3034764520985ba0b0c764520389c611ca889c54b222547de1ff9246a3db19dc19686a6a3af191c32d415783d60b6c0ab51c7a38e29f453b859b1501471e9c68b6f0b422e321fbc3f707ea161c27a44cf8c8a133c33051bf8c064dca32ecdbb0cb946ce7e483b0a33f15141c2519b8c0249aa825c5f305864d7c82594cea32f17c4910517f9cb64c5a8bec545259d45a60118234a2bf00548be48cd919a0b54467515da92e20b28acc23d25b944de388922ea20b521c0d947d1a07e1f243e850f38be6152c83291f70f4543c61618a408f3700dc879879aa19f4b1c1fd47d9806e1f62860c4970e1111a6a4d800f08d142860118472a11f0a4400c820ea117151401b907ca10702b42de91589fab07bc7ea4a6794ce2d52791c1211e45410e29b852d0b6140de00a9262a053011c814498b8c5243d2183c98b128a0c1c4a344998c7e1262317c5a90b5636ea0d0c6d70a02021c0d046218c5e188429e5029892e054406f84bf0fb640e43e4921ca04b00dc1ff83809fdb009c8fe476d878a0dfc3d1879f0ff240ac81444f983121a0494482f90b1606e427c443f887e09a2358c21d01561db43cb86b09fcb1ba485246b1849a1ac4a474fe1849a1ad489b4fdb8daa166c8f94fd582564c12180c17306013f4ea7b902518a51ec6094812b0f613f260269348833f13fc0cf411b810e046a7dcc08522993ebe7c884051f453bd656681b0910f4f5413e8133110d3bc62de859f28b9098603791bf04c249da1d0d23f07413a4e261851703a246ea3d8c7b1248531360178c4c9b8f1584a414d25874a410c940401b8036349230fc01b0c3d370600d94e08cf3006c33c41838036060a566c01b159936ee00d91c69b6f006c8604db58036457a6afc01b233d344600d945699c7006ca0c4c398036475a2e6c01b0b99260600d93c8918b006c8f648c3803645a2085c01b0215230600d90ce917f006c8bf45c38036170a45ec01b214122ee00d908e9173006c8414133803604ca09dc01b027500a600d80288a7b006c29e48b78a4220d245ad25118724bea459c1ef28e122c601a8380915f076c369489f8a5a227a410c6d51041218636b886090b30c7c42c48ad8806534a44ac6750d451926324889490a3060442848ab8ac6338a453c4dd13f509fe36f94e8827304e413f48a580de181a3d9c3cd0f65228e00d9104914300cca32489f8a6626020d0c1ef0341225629993c0912719049e548878d8e0b42441c5490b45220636f906c860313fc8d9426d86020b54136487f806a482a43ec2cf059a1b040e8836690ef18a432f4875a92a0cf2439c6d7292521b609081b0908707c436c88428bbf1b640f885df227921ae0f8836090d316f4a304867a7da115a432c1dd04ad218e0f8947890c30c1ca3f485f815a466a42ec0dd17f9216627f869090a7128c1d9468f8daa167434747d58b96095a35cc1f703610e5e1cb87c10faa10ac35c937a90a30a1c17e465789ae18a436393368cab195432b86d28cb31b343618658909f190c2b2484d806e037c950838490970c645184849a5ca0d62423c6d9252d21164228d9907863e1a422c3bd07763692421c5df06c11dc602b91dc8cd3152c1c2463987863cfa2dacf3f1e8e0f0c6c3453b9b120eec6c94539877a0f247a84535884a115a297c6db093707fca74445b8db65122098c29b0ee104961e48ef48037006c092813088ab191c9ef43dd8dca4eea1edc34702e634421cdc27d1c690e6632382d28263134c098437986564cd21bbc03124f90dd6196826886e7404470543698d8e1a9a052c1ef06c1009e81b9214804336bc6dd83bb1b99006e010920911821434052886906d2214c0f68027108e2254443834d0156006c26884c3114e22f402b812b01961c6c3818173113a21da013c53b0a5e14e429a8373004e22021b9c0a510d20da442981ed00420dcc45c9203110e006c22384d11186229c89880570f2e1c8c3f7437386d2214c052886900424824460837506ee1b7c00d839b09a222f44538057072e0e646da43698042482446086df089e114c224839b1162229c45c88bd07b20e5c1b440a5a41a0082013c021062a0c6c24e80a510ed006e906802706e6006c1bc916510b90e6e1ba83790986528c28b437d8786126a062c337215902961b983790c6e224a012d1c90d7e4cd2010d30906e60de4010811d09aa122a010c0a5118a0084012887708a614e41b98379232e0484248844f29c6031445388b10b360dcc1be839b1f910df61ba837d073713ec460437d9ffe0eec7f240c5889e465c1b98375114a22fc45784fb10fe16849118ffe804b049401284d1026100960928131098623140528021018a0dcc1bc886910ee214c09081ed004a1242062c6d5118500968cb837d004a214c45c80ab253100968cb837d07b600940b7845507ba0e6c0db807f10d2229c45e88530256015c381871b01890e6e297853906e60ddc0d385af106221aa012c60f03ee009400d81b303620e6c17f879101421fec347843d116e167443e4455868e0d241a68847112a18e444143dd8a1e143445d43db8cd223021cdcf230366225417f835e86fb229c1be88bd072e23041cc886900ae214a1ccc37506f236ec2728db686fb0da41cb88bc86d30dcc1ba83771f5d00861ba8377088e1ba4228802108aa2114424884d232e11349cc88511096) (ReplayFast.packedGroup 6 0xf6e28683da88bf149422f46178b7e185a033c20500cd4c160f79304804b0cac01250c38662430a944d51d14e52906944909a8eeb31b43ba8a40a4771bbc91d552d933203ec507552ba86e0b4aa94c2db1355549e5a482d51625549656182d505b6261a7adc4011eb5548e6c3840f1b29509e2048f5a8967509c24e413b827612caa90c5c3291d546e4b293e514e546568ca86d2a79b2954a8d8a48948f4dac523411982324f3453a46d18da20a3232ecdbb0cba1a54369551f80f20fd2a8bd51712b554764ed831f153530be1828c2eaa370c7c4e455198d921aa2a8bc967063e24f2579ca81063e274208cc319062e2772084c119021200a243ac87506892b365668af2aa2b371c98a5513a12220c2a88c18309e501f60eb807d026527e6a0289eb063a27e2a87c30f13d55436181831b1411542e13e82f493d30c0c18d89e885ef0bec0c0924705ed46d61489206896f12dc8da853c8c9b19342b2550986a2078aa83c629291104de026813707691d3e2ad874f24cd541618e912aaa070ac49924af395e60d02a80cde9047637faa69c58904612836a698a0d140a0c4450b52d19e92380411e8ed89c2b16243694deb9bd63852805cfc925a2078a6f8d349098e52126f5c4092015350611f823b1be237ac6a054ff9f12369c1e48fa89be308fc11d8df0a9f353e411f82391dc553e679d823d1dad53d66a58125047a35d2a74cd6f047a3652a71cf3b1bfe103c79753f985e24fe41a88dc727f20bbc8d94213a9a6084a506c303063a2832a70c30712a12c9e4b48b2706222d5aa69c31b064e0c3c59554b5809e2b329fcc231045e14c49fc46dda96a2d2c1888b248d4b1b7435254b5863a0c0c59a4e879d0e26aaa02c31506420c8c50b4e8796920b645894d619d0e35829bfc341280a0d1203bc07726fd528e11582eb286e0b42a1ec5fb2879527626a8168a92742440d84aa5893a2a944b9548f8b1a14f2a41c07704693a3e74783bd1ac5520603882cf28331b1ca0c53d5a7aa30c267ecd2907fe33f2718ce310d4551fe350854d28f33c4c2d742f18b120bc2a0cc58d286d25de4bb8490835706aca0c4185855e0bf40c281811a2151c62a68e5b0b5d51962d585a9286d505e00e9416895712ac8df42f185e208c2a30c22f0462005c295820ea62b3f241d952cda62a083c00a8019259a0ec298ac5290a5a4c541d84e318cea51dc4184e21a86e1b4a6a5ce211a960f24718545b9b963f141e48ffca8af191c22d5257a4ae4f62710ce211c520f0c6a452b783a6076495b457d8afa19ec29e5195a32a193429e544b95ce26b416b8b149203240c46582d912014c3e987805ea89300ec9b354438a2a130ca04543d8c06124233fc01b275d0a2e14582fd0cfe14f284ac4d70cbd3a761aa8dc721293a3674e8d6302a6372a743ce271a7a054c6a64e859c1e38142028e0a9ac3389c6a24d5d9b8e0ec26adcd5b1d0e35841de8e8c9ab7356c1e483bb1ab9356e6ad83c31d0950de327864b0a7950d60c184f6a63b00f498e5419a4ca02840a1940e8b0f161c36954178046050aa04c1e312d6050c9fed1d109214fee177833ca7ef0bbc03b92eaa7ab0bbc0f153cf8d321a7c3694deb879237aa9c3ce2b1aa60f2472453139c364c4c709537b864e2682884d3871fcf05549bd4fb79a8a38041de8e02895b01342564d77a212040a6bacfe71ae73edc6d983bb1b7d04966b98d77024a35d26bbc3bb077a35da0b3c4d502cd1bf637e8f3aa79736ec32d53c98116022447153c1810a283a6cdc15f02c2078a422c8451b363df29dfce3f27f638929ddd45b1c1931962a18c64a76b1a9c36393b38aca22e29d4c07924e94e9e036809ca71b15449734e9d82aa053c74e53879ab2054c6d04c6f82aa053c637537b829e39ea9b9cd8528963cd237ec6fd1f511e1e3c38fa0a6bf07640e981b2a6931b1c35f865aa5bb4d2496e8a0ea6930c7418d8a24a65b00f420f93669b373e341e48d9aa6270f246a353098d3617ea976c42108ad4b761938b4aa5a312941d752838a8a4a0a82cc41f20b1492e022855b24954b3ea0780a0a45303ac01450cba19648a2963c17d03614ae645c86a2a54318c498950d1a1a2406a94cd38709394a5e00f84728cf319e4278527d96ba0b6458f526ba96a12f2931c7df0979491e302829090db0cfc4368340a487161c1fd430d8aee0c320c5c67503151ca606f819500661f443948102a47f410489a909a88d3151c2ba836f09ca17c43fa85270f721f3c234522f830a00a2579c185030200a2256c4ad15e548b603c83f8826b0d4c09a81e2a45708a4944522385d64102878c6d31f924d2a7ccc1fb026e50d27c9c8c11e1f228c12b4c1d853643c237ece811f1e369c39587110f4e1bf49558f888dfb1cac3839039005e053c37e8fa129e248647cc847b1f591cae02383c31e1d1bf66d386fd24460a9c2408fac8dfb01042ab87290e561f2437e922b0726120423a8fad1f323e942f88c1d08263e4a915c3b7079e48ac7c75223805e053c23a810101be3e6290ec5430e413c3e0a7802f00bd1e1e78787871f5148260b687809e1f3ea41e58da68f0f4b2414b85572412201c40485f50f0e3cec6d3815505ba3b2402282c3189a3c3c8e28e80a4134b2479d92091f5a150c2b7855b1d91482614b903d056a3a04787815324121e142fa8da7005e)) (q (ReplayFast.packedGroup 6 0x1ac456192b323ad1ac61058cdf0cb60af488246a580da07dc743891f0416221c8e282af036518e649089a314ee2abc5a18b7103da460c16d82d90e462b7c58686b11c6a09f4596453b8bd614ea2dad2dd15e514ee29d85b52ab2134c3b345b58b6a265c29d83fd04ce4bbc05145b58a76099c2ea844d0b6a4a0c22892ef1fbd16d6226853b04ce175403f845114ee24844d181ed088e2da405680c90b6e1e541328b43289221cc1ac8b7305fe3d2481e86a48a77113437485d504ba3ff41db9559271e1d9c22385150c724eec4cb8a87047e520429c93f92ad914e62da85390a7518e69c782670baa028c01d9449014201b4035807128be3d6c31c888324be2a1a441c1ad290e220a31cd5590ece0edc1378f471b0e402c31c4883a35655144418d9707923de27fec44d1ffa11448bbc99716e12c0e9e48b029ffb1134133803b014201c42288f5b16e1220e34388829c9b404c0da900929692c1600f80bd2749084e1098a4695872b0ca92899905ae2c126fdc6970ca91a969a486a49bcf39247268de718ca37ea0d5c0a3014200740d54f73a78224624c5c98b0cb53b4649e82d9139523be47788c89bdf4e847bd868b1ee535365a589ad05b22c52478c31d12a11b8e3719285218e36b4322948491df23bc4784a5b94b6257266fc64322ed10de21b945b086e37bc7e28ed11b963ff42c58cdf1a99548e092823b1ae93d267a4823b2acd520679c8f2f1b0a0f24ab1525faade4e3a833c4170b06419a70ac40f1b5d247e5a49529093923ae207925e910f221ca40488391060e1a470c8eb123e23825facbf51c2a4ceaa20d5231a894e1e0429313a88228526a0d3131a824e1a443c03b00de4c2c82a91ff0a56221c85b55738b161092941d2831c192266a438898aadf55bc797823b1db155beab5823b2ade3612ab8c2a11df5497e01a925eaadf0f2479c556da7764b44ab5823d1eee0f246ca556b9dc20f246b7407d859e0b34a1b81dd0afe01f2ab2c1dd00f95426193831b16cd4a0e6a28e01006237842ad8e0d250638024cbc9972a1210342078f72aa13383c2058e0aa6cb0b343294185868206141a251d394ce474c58d4ee79c263b9c11e8f889c3338647098f8908223e12593cb2726c93d6eab2950908163d6aab4c10f03463f2401455679dc23b64ab38eaa9e933ddc7a48ebb2acf551464255659e923dcc1ff8f5caac73ce46c28f2f1d6600c46425561861e2d02aafc3270622282a441d0791105557631892b2a2bb384c70d8de322ba351a3b3cf6b1b1e0f247a1456d8ece15b2aadc6230c6614f2aacd5591e8e0f2c6c35559878a0f1c6c955099e8a10147a054e1a81e027a4cbcf491e8a10447004307860e53844d08305132d50fea1f950892c3334c4b04d1d88863472aabc451014645942d955559c92379c6a9915d1c55554e4d188d3129655460428d4aaa9f35d46a5823f283d54869d282909b570f2c6d54137826e0f52256c4ad08714db614b8344a2ef1b1c3209520845b08b412b51758ba245dc3564563a8e60eb49a8856305a5389693b934304ad35362a2954e90f749b49b1875701124db221bc4371bde554443d91751a9a389412483c92a9e162c66f5551aaa245d46a683c91c49554621b917510f635346dc926d0eae1e94712859f10453896712823f1f0535366a6823f1b41553ea4b8822a2eb38fc11f8f9e9def17448ba4ee9859e12b41664def9bde3ba477b82391f413ba611f823d1dd137be6f78e410476385a934cffd24d2372aaa6c4170141547e115951e8c3705540a9861b1ac208fc6ac554b8aa249daaa4d437059d551e2a285491eed551601880371aad550e7378e55047a3752a80c59d138953e6a7c95011c1d55062108ca8aa7f06b4654553d8842028aa9dc63709254c4693187a2a12342440da51d3855e0b3a30dce8d23a5185630d851d0c2948e698880fea10b4754842933e833f167436a819e8f371e6c3d3800b2471461699f80ad230954e691f8488aa6f1e543fe859d0bb554d66c886871b294cd600c847281e703cc17d46eb8dd64cd2a97d3a505255426a978b2906262d9a45ec647118222f29f1c53727c551f6a8483b28ef71deca3e8ae6aa67230412b551f91461f529d9d3392765060e0c1951e917b213c45e5531aa622b4c4f7831f15dd54c64258b57064a2842425c317109554bea1f8a14aa131a0c6e3428b8d361a54710418183020a2aa0cc6cd283150a614993e72689198636786c50cc12f4e3728bd29ea31b3c362865a86e740441b98f5107fe381279fcf3f28514e8e53f93a312c948de2a68f130d2a16ba2c3c58307e503be07980ef2a120a3a2c1c5830b0d432e2bb90caa2f30c9c18d8adc8bc314a491b44b78bc212da7a8d0111c013cfe79f8f4707723d4279fc3bf078a3cfa35ac6b522f1501636d93ca9c6710342058e3295e72bcc5364e9b8db61a9a710c3531c4138f671e81931d354fbe15782cc8cbb1b6c32e53e38a5a16ba9bec6c70d9215929adc54d0d363c4c2d84db5a86e36d2890c5372241412e153904aa1e70a848794fb986363ee21edc1eb07b5185e0f786169b6f07cc6db52b7a7de4df24f4c9e927c50466a02811893d30c544f4521386764ada8acc03522b1227e29b889ea3db1b848f648aba51e484a026c04d1155317e0f48c5ea28b079c8a24277840609da292c54b26b5) (ReplayFast.packedGroup 6 0x13540b4903d09aa05a408e81f9071a04d42228169231614a409b413589aa098c0b4811d09f207e41c68a63217604d412d865f0d56084ca30941f0c3653e453f467b93f24f3227cc4d502d2047412d81f9217604d453184f927920be433d81f9210e0e3485853c9a6ee14b48e2497792ee0afa7b8cf710d163ce237ed1c70df94da6a9093e72209298e906940704c60d12185ca630616273a867c2571dee50726f5cdeb26d138a68678e291c92102c72250cfa19e3f342068ffea19f10442078fc6a19753d40928d4b219635d2566c04f159903d607a90cea46f1b1c35f923686130c248cc50cf80f213b486753c19ee239b40ca8e0c871b4f0426c838b071a05a408e820e82d705ac2418162a783113c30953bf823a4b229d8d51d063a0c6c51f53a18a8618429c4d1e521aa08d433e84f0a6f70654285536b8d560cf433b86a2a48f557cab08a3e88df07b41a6413b804611bc09d51798a8a0dfa4fcd17913f1428685083f8a20b441492348cd814600e446648ef9e2623ba97ac45127614b960428a3ea50b193c0c34f63a5ca251a00dc01b1b76061a02dc05b1ec524064808e72a5070ff49414469880a11a2841c6d52105047e08f936a886f1b9421b422d8dae524205bc0b704590856150821487430db41d04df19ea237c2941c1a72a2549d611c8ede97af112c5eb5271a25247b4973525f8ff2185291cd1350cea0fb49754865aa124c4a140c281286e0b4c4608864a45b1b849da4ee5a7a64f5a142c28d0332065c6ea4283850a0a0a502ce111e7a08e47724309864227a41848a0496572194169428f802e4bd208fc31506120c8c595410f823e043c01440f3852203cc14746098aa2423a146ce5f1e6e06546ff40eb81d64ddc304828c8dc71b8ca2a51d78d5a09a23b6c5430ed9474e2c093e12251206e40d86d297af154491a8bd70b6546ae77b8268a33327a4564950f1491440636f9100949b0214526516b8112237a8b4c4d10925095612a8268a2bb3c3c13446cf8d821b3a2bec57d05f544fe1ea84430769285e26e81fb088604de09b816a94274fc450844fb942613ec50b4b63905206c2509c4fd0a022d8a27dc4fb14252f5e36f8bd6a243150c90a510586a20a32858c4891f6211ca848c491098648fa840c73101fd3ff626191989fbf06a4ab44fb1a85a124a7c9d23900bd3486a0b8d2081db124c24480ed2191178689085e10a9a535ca1884389e9300e49ec92f301d20bd2726cc1124cd039e94990c901ce0b42718c07524e936be25d8b9a9a932d1c5c6831f1441350682381b9091534e6726811f036d0da6360836899fb506c22b4cdf9e3a100c6fe4bd791721a9a304c60923912c0e0c98e4495e7136c26583ae8c5b05fc279428385063e4a1a6c34d0c59297e04380c694b716f484049019bae100c73b46cf8d8e1b34367919491e315fc91640ef81de0a42477cdc70a7923360d492ce8317007c0c5488392ca0b5c52f485fa16236cc2088d48909f17d402f481b8b120bcc8b4916a8ecf228c6cd46e983f61d62371d50d28a628420d5cfe503551a9624286aa8cc30ae41a24639806e00c46ac461baa4e12722f2c15f281e44e229dc0eb268906ae2f581aa886f19149c443f187e223c44a343f186364dea1ccc13d27dd06ae0d5853b07e20e642698265089a0edc374826726de4a1432f86610d62190c322903d088e0eb46ad86e302a610dc2f288ef12b6021c88b8ed08bcb1ac4aa78089057623344804437876e257c88b955287330fc40d5853b0dd2099c132825d089a111c22885e5086e132c28a83991062221c427861b0c8e49c432d85551035186e5618a5b0416206c30d82bb057252246a685a12aaa524c581461b94b61aa46a685a12aaa42445814399934618e45a182d91fbe0b6c5868adf1c6a0e641579012886f14ec1f88451088e06ac226825d04ca099c9b7865f1586296c31582bb057a353421b861b134a268c4cc885f11a10fc60d5853b0dd2099c132825d07e20edc22684470d4a145444188310ece158c44ccd751a961044207913e8ecf414c1db8ac522461d9ca7a8d4105760ae444384a3093e161c71883412a2606c22c3c35123ca161a443c3ad075e14c469c4883950e0edc58d85631a9635d4533813928e653d411f9053108a474c15d82b9055e0bc43258491059a3ec423946a5876e1a9435887670ac635d46d68411081e3f1c1e58dae8ecf244c04491228d634efc3588d51078a3522358c3c7079638a2352c3b7163624bc2b18d4b222e2a1c0428a2e87e3099437481ab0a76099c226844708a217947438a7f1252247c5b8835328e6158c0448209041604e435888310a2a1a9415d82b9055e50f424882cd059e11cc09983f1286d1a964428e4d0d491ac65b88a7f0112247c35882b91ac226aa358ce87123e221488b86a5a8b245720d5c267089a028c977844d04ce00ec050807100d6007405181f70bca512413286a50a761ba435881ab06a651cc3b3951b2a46211444c923f237e0b3c8bd86c727151d9e22682670076028405181f70dd214ec352826504ba179400e86b103560d4ca07820b110e0abc8e291ca8357512401d80a100e2028c58d91232a4621149cc81ab04de2f5c67e46b1889a099c0518447076e1ba49cc83ae8d4b14ec3748267089a1144132825d007651242f280a3014207dc03680710d4a))) (q (q (ReplayFast.packedGroup 6 0x115c04c81d902f605fc0d3809b884a27649a6902e813306cc22b809906760ce4082807522ca145436f81b1082e026c04b825507621b7c4c58dfb0c4e187466743b1820a1b7c36594870d45095656283530266078c134825504a22cac3639125283106ce19d8339020a01d48b285150162113c9778a672506034c0d8410580ea45944ed917b10a60cec35085eb10ce15441078019020a113c8218ffc820b214c03a91650a2a0cec9078551041e00549a788ab2426219c2f586a10d320ce419982ff0366163c25c86df1c7614cc29b90430762112c04c943d0d9a16e416993cb0da22b14306853908b24e645a4810516622e04588877f15c538ee429807522ca145419d920f03624fdc2a892130bd60ce4711d53304d136ee03b81b0999f230413440cf8a2a3ff424891af019e4742433c85306764b22429c5eb00ea06dc0698075036e10840d986df10cd06ce03a91650a2a333c0d9817903b6076422181b712b2112421e844713b645ec82188531ff9333e224844700ea459419c833b199e4fdc8d54ccf8a2a4ad24edc07522ca14542bf8415201e06c40d9833b241d276636f88f120da0ccc86a48f19de610f496241a5a8ce41f203ac1a522ca1b7c23c8485203e276468a88f106724354667933913b6113c226843d1e1601d481749db834a45942428479203e276468a86df199e4ce4351867311e2435419c9477088e11244ed4ccf834a45942428479203e276468a88f121aa0ce420a928b1c46111c224857f13b738ec13448f1a2ca145435581b5082a23c24ecd201035a1aaa352c9a324862d0a29dc5eb2469069635281a5207a459424185150dbe0484881939925de4834948918b255a1aac99c90f50a521b2c33b82ff067206b429d931510620b3c0d58a67090603e425c853915be2dbc4c389a321fe2d0a0d2d03d22ca120c36f81db034a1aac1b48f13252206aca2646a5a2ca145436f844f199e11344ed8dbb201206d4352817b207a4a449e9948d13b209a26ddc9db207a4a3c77791c29aef094c71049db835a1084352916491e729e453688f310c629f24ecd2eb04ad275e905919d29ed12b60ee84ac93ab07a4042909c93a716f42df8ab893a317ac63285b2939f0c5c18a861e939b034c13492651e1d27260db8e3d0c3d271e1b89196927b12440d983332081237626d83dd1e2e36ea2e3c5c727ad19062e882688c3f0b2449e889713b510a62a182f78be603746bb42c9a7660b244e393b713ae04ac4e7861f11ba190417b842913a2015c8db87350b6e1fba214c9cf0c82187c46e842910d64eaa214c9cf0592271c30f88dd01561e5c3ca87230f8a1ff4221844b08a24d644ea89d313b216f421486d9081247ca17bc9cf0c824edc4eb82f713b607bc16489c7097627443188629089627244ee89d323e21e543fe8fdb2755272e09584bb236d190617b89db05b618c44e4461f93b6126e372849a85ef1bcc4ed42c99da2276c26d86e504b24edc4eb83dd0cbe2f4c86386410c8618c44e589cf03de0d544e492a10c3e18a44ee82f7059208ac4e642f79392272c7e280f305ee09b44e653cd8c8e0f72768c259139e05149e682db1da2276c22a89c8a79b4edc4eb89d10976096c46e8259139e04ac8db87330f2621ac12e89d8a793158c9ee53b7886e276a9d9d48b13b54eae22889d89f8b3f144ed5383815a41241cb871a9f8b134c6c04fc1a1f61e5c39187c52706032278dc57f1e353c7e16786010a7908962bb82249d270b6c4594db78c6e2252119c2331f8127e63619518846708cc9db8fc4846710342058e4083e711ac74985170d8e4eaa089c15f0226041c0f98233003a01cc6db89f8846708d411988a31e3d4ec6494808514454d6e301919508e509ee150827a90a7108481b854d25da476491a935b2686214c21c5375883a49fa25ac3a9096936f61e38dbca6d312ec51d4a13a2ca4bd2471ca2111c6286c4318a0e89f713ec5094dbd877236f29b0d0d508494c16764887b1f114a5ea1f8844a48743fc5b74ff1890610922c4c58904652cee0b88b3a9f3b404c86b8c309c7b3e747f88e3c9f3b39ec70b81951f3943762df945c8ee71dcc1c94cdb88461aaa264d0dd14950a568218294876b4ec45b3832714290ec61d884c90769029e2b080a6970f288c5a48b8719b62e3a917ca310b3a28b28ccc4c30ca543fe36c9304a1bb02c41338ad115be25ec5718ae103de3bc284cc879174216745cf4fc38d0e3f0a4f4c2070ab211a2185d3d114e10c264f4830906164662610cc2114e9421e35190f5276541e69b09266961f3c2c21249a7a52e0ed24c3cb0f134e04bc4c34fcf8ab60862785c89524861a8a05ac5830169341e9ba856e98ef08e411f8c7690d3274453e8a6d10d229e2632c6df28350ece6e383b289df01146c24131858604c203cc07909de22ba57dc5770719298e79b8f0b1d8a3e9c6328fa293f3057c8268d9b245e30c233dc5510b6113be27783f883f3211409282391a95058e9d293688163034c058811703f24d3c0b144f9911a13e47e785471f9913e62a085431fa111163628afa871b151c2d3907920c9084e08c867a8217042c4e8831714d904d6a2c90dd0b69042e18a8321141d0166018907d21320162058c0d3016102ce68383ac816304d40ee80b10166042c87f413589aa04d40b4811d252104de8e992e6826b) (ReplayFast.packedGroup 6 0x156c04883b70ad90246782814f01b237f40ca8033052e184c2098f1d1f261ca41e58f2108ea3c92008c08d1e5a03646fe80111e0a3cac6c18eb1005a011457e8f150122092493687570bea1c040d38817029e1cac02f8f1907961ecc7928f1d08ea15d403283e51e52139479041a7811a3cb4048825901b237f41058f11057e08fc79486ab0d1a066413a92a30c3d02460488f2b1b06023479680d91bfa00b42a08269034e37f4788823f0022323c794868d0332275c30f8ed503ea3e720d3c09104d23cac6c1808d1e5a03646fe80111d622bf478a8297102e0d8c19a8329066e0d947948011191e065430f922f047a104c76a8f1d05e230c411793f50e521b4c0ee83ed09563c82048cf2b1e0a360c0468f2d01b237f40088eb1052e02fc12d80911e22205c92c870d0e161cb438a88a11e5102460168541002208fc0d380910d1a3ca20d3c55b04060114016854100223b542c58f1d06de15d4032926f20b61c4c810903f0e9a1bbc936926707ca1184336863d0bf21dac8c840d981a6036413282e9057e0cd41348e5d1e0a0c146c1802f029e3ac402282491dee3cac0d3926d08ae1d5c1db884e860b360c7589449034e3caa174c12104c9069e1fe81a684eb3c144b38a7505b2298471a8a9a84cb360c05183fd1e563ac40d3c41f15fa3c5206cc0d9026f107c0d540d981b2397414b80a3031a3c146c18eb1035600bc0a780450c260edc7c940d98076023479682b91e22036405080a3289201c43758eef1e5235ac78e8405164d03660908265011a3cb415c8f1121d63b5411d861f00764e9c17a808d1e5a0ae4788823b07fa036466d8f290d1a069c1828a7481b302347968f11047615dc2ea8f150a923cac2d288130f4a46a46c1408d81b20afc0468dfd026e09d478a842325fd09d66c1808d1bfa04dc01d841b1e3a09d413bceb115fa3caa13ac3ff1e5104de04680d31bf903666c1808d1bfa036478a8423026e16cc19d9540826f02346fe80d91e2a25641db8423102e3c140a7802f052e099c051818d1f26011475840d9902e3c140a7808d1bfa3ca401d8297026e4764133841b01b104de40b8f05029e02346fe8f2900760a5c19d946301b33c7406c83c91e5503661ff802f0f364092046c297026e3b5404682391e22205c06c8f151e52360c782814f032a103407f872d0f4646a479540d99b063c140a780411d620364386872d1e52036e0ca80fe81b301140a7803304ed023603f85511e0a17ac104808d1b063cac758802d008a036c78a80d9102e053c13a8269049249b43ab85f504ef017c1db949e84eb0cd417440d98aa217ac0468209026e3c4415f8f291dca066430f810d1e1e09a444e80d881b72bf41fe880f19bd03667588f2b1b0617ac2d983fd15fa09d2046c5eb026e3b547828c91191a098c12d8d831d62023415f80d90242187a06ccf1103323ca2046c045005a02c405f8063040a0bfc40b814f24b2216c4b1895b12a61c1c385824b0dde1c5406c80db011a07ac6869132826f17ac09b855125ce09dc40b833b05d3187c0ca8f2884ef0afc788855125ce3c1409b858100fe3ca41b481990c3e4a8c809889d2a56116c89141378b0204dc78880770aa209dc8de92eb04ba4a1c97342779b063ac40228f2b0ab604dc78888170b0201dc0168551191e0184011807b1e3a0dbc189824904ba094c13b92e701be1a7c34c911905d10c4e03d8f1d004604dc78888170b0201dc2a88297191e44a417892870b5e17a42f18f2909ee1ca4174d35b1e4104de2c0855105fe3cac17485eb026d0ba67588d830492097443d944d04eb107478a425580c61d7438a9077219a024c18994f6836717ac8ec41a78b1e1a343558a6a820b01141618274819f105c05140998d82226a03ad1650a2a01d404c8267089a04140d386df0d4619c4067867508a2184c7fe41a7a2ca026424081aa819f006400f92651de902ce5b181b68133459426986df273201d48b28515019e06c40ed81d9036e0cec68a934f01321b7c05985310a6e1724339952f26ca22ba059c07522ca145406781b103b206dc19c8d150132112421e84430166403c13480f1a19e1ab2067c0cf020a0ec422240cf813210f4224807522ca145406791cb00764b3a067c09908920ce432080990886033c8b28449034e1a5c19c81050a2a1b7c36980f123ae27648d540f189465452067c0990892041436f86ab267243d4351833306720ec45fa867520ce475c21a902e81330264964810500ea459419d8eef0c6a41140db40998dbe4fb404c40b380ea459428a933b1b75026e287850d172d026604c810500ea1aac31b92b3036d026619c8333020a01d48b28515013202cc0d8817f2506026c2278b2d16862dbc5b68a770cde0ba412d8aae813701d48b28515016606c40bf817b03b20ce4082809b08ad02cea4381050dbe262c08286df0d4619c433a90f526720ec40d3807f01320cec19c833305fe01d48b284b90a2a4e647fe8491127a033c22c91bf01e20b440548b49016647bc5c540b392222414492877f1229026619d807522ca145404c80b303620ec429c91b30a5242da059d16509a6041494181a703b607640eb809900ea459428a8685016602fc227825b27aa2a1c96895452a8e4e3c9dd80912ad502ce0d3817f02f6026408286df08ae10949cc80b30a71026619c81050366)) (q (ReplayFast.packedGroup 6 0x9b61e9949e84c303940b08e9700ca0104729854f041e00b417f82bf04da098472b841d24ed09b60168713053a3a92130c045040603940b08e9706de40cc81086ef217a499c06b82e10582107414a40139ce23a9c0828ddf0a8200b42ab8041041e394c0098e9f03bb0f2c390870f1819004e72980450a8200b41e9861308ea3a942098e991d2e019400992d7047e077210cc15520310416082803d0aae083c738841f208a09d40838e9f0cbe3aa40aa91cf200d041608281ad8aae4112082ce9f01ca39c40b4865f02aa2702072c1ab1aca08646ef802d01ca395c2f58ea90baa09742c58e9706de01949648ea71ca639c42a08203002608fc74188170586041493380e320423a643ff857108ea3a7a072c5eb1d5208646ef823d1aca00b42f58ea91d4e15047298013035a39c474b80e508261c443098c0d07a63a7a10cc41f042f114430941dd902e3a0a0c8c03b03665504210855104c206ac9a1889d139904fe038803b0de903960728e528027394c2ad857500ca102400991b90eae1d4c38b870120ee024ca4d813f0b4d004e0d68e5303ba3a942048065035a394c022855b189e312c0c8801301cb2024390401388120194a4d84e90aea493c902836f04061c1438c8013042e024c09680af09fe1d1c3ad827101c907762ad87b7205615ba0d6ce53008a156c10183b70796184c74f841d0826107c23a8ea51d523a5c6ef8e9906de15d4032802d2536493c96b85ef0f7e004438287190026086414e80d705823a0c40b8290827f13fc752413d88163a92089cadf05b6268a050c1d903a606c2048c1b70c3d012e77b804b219d0236038954c804b02842698091227201c495f80390c4e028404684792a22120c9d3802505660ae414b903d09a2028c03590ad20aa0bd408990ef108a10f428a900a8227134485680a300e201ac82a82f5257e5164a9e84d109860ff417a86ab0a26510ca3e82c102263e8c7c88f0d08c23e5a089c13f111a0dfc3ce903f035a044c09e8f08835b3bb47cd8f9523ee3e9a09fcf8b1efa3e047c48f071efe27a47c2413d8be61492089c5f10a4903ae57e8ec08143009404882b9207a0acc105860d227201c4035931f00724e9c24480a101d654f43c540eb81464cf49d3905505ea4afc03f844d089609a47118ef708e21924858853308961f8c94b8b86814349cc8f0889309ee1914239409182420092014c13d05990096012918b0a564c2c82a81a9035a068c99d806f0a5a4b2481e86270072024405088a30052078c2448fdf19c604fc2399377107502468c5852b004a41540d4862701220286885904c8123009482a806f231614ac0488039207a483c0d686ab2616068ca2483fd267614b429f92c90c4e228c0148fdf19c609649bb82f926922b1429c80a106fe3cbc26881648143009482a81a300de189c9648039231614ac0488fdf26160964451802919c640f499d81ad0a5a4ddc17c9349158a14e490785f90d5651243d187e9031a0ff4225850b02ca298a048c1a900de189c01c81131abd009631e81ad215a009431e81a32592189c01c81ab04d202840488766814340f4964920f231614b431e8025035609a40508ef7035a1aac0d481a3031a14ac313803908f209b400f8fc901723c3c67186c9275e4ddc075901d158a047c1fd85f903b909b601292c9231614b431e81ab04d2028408741dd9e6e3ccc7978ef90a123cc2050c1ad0352068c3138039003a008c0358f0f1b361b3436491c925d20b3c261896a804b18f408b826d2316010c81e865f007219740508071206e189c466863d035206b40d1852d259212240128ac5028242c491f913b0d8e0b3a012d03d0cbe07748c5852d25920094974887d12d612a4320465d8c7a025c81e81ad04da462c96486270072045c7ef865f0c830f546d68043215a247a31ed18b0a5a4b2481e862700724c7c89c92bf219201c4046863c84db00e4136931f22724afc8648071207a4b248c5852d097218f69a990a521621afca1a426d8972462c2968529259240f43138039034606a41368097222e112c20b843d0d821afc27b91b3277242c2136c1170072028403892650c4e233481e920f035a1aac25c918b0a5a4b24244933d25de445c35f91c922760a4c94a8141158a17e47ad8b39163a2bbc1368b568c6b0f1c2a483768c4f494c13381ab0c1b107c97f92c88bf337bc79e8f370d0e3cea2f4d03524cd179601a909e8bc7065c2e4c037020642cc83e45b9a676520c0d7411f823e16e456e8a5506062b3a2dcc685148e0c4418e8ac881d705f407582f483fb1b840fe44ef89de3aca2b6d1c5254912ae2c08c01046911862728774888b13141ea41fd83fa0d9a20dcd810cb905862bf8160883318a484a43b185e208a413e86cd0d924f6a189c53d118202da182d41718010bc6011801704523c3a174d065054e09de92f87a284eb500c82c4265aaca506416941f5881e50520d3c1930c3d03fe0cb80fe82c3153c20c85b0820f17acaa0886723b103661e38c0c811b058404640918162041c98f408d81621792008cd8300224b2478a808d1bfa483c796827708163ca2046cf2b1b0600449648f151d622bf42068f28802303646fe808d1e5a0044788823f1e521aac346819928762772008c0110356205c79480d91bfa00cc00885d5011a3cb47828f2b1b063ac42a08045029e) (ReplayFast.packedGroup 6 0xf1497841a7834e09bc81d81ab249a02fc05881af05c62f3c5e2823918c22eea171c26f034e06ac92680bf016206bc81d836b053e080c018804505c6328c6318c9307924d8c11c821f00ba164c5fd870718fa189c61586ee85c709bc0d3903b0356493405f80b1053e01140d78c7f197e31d411c8593182a189c14f835106a632fc1718c74835f40ec14f835106a60d3c0d78237197e31d465191231ea240f460c82e3988632240a782c305c6261211bcc95053d06be14f835106a60d3c5e78bcb178a448c7a88c19178e0b0c1718a56834f07540ed8353069e1dac0d5924d017e02c411b8355179e2f2c89187671ea201fc81e81af034e2efa3b3c35501a62eea1aac0bf053e156c1378545006201141e48d06846f09bc14f82370b260d545f48767006201141e4907886ab151414f835106aa16245dd8bcf23fe08ec5e242378a8a0a7c11b823f0b122f3a11bc35106aa330c3b48c77046e34023b5cd31197e07540ed8353069e06ac651924d0162034c60a823f22463d4481e81af034e310a3b4c29f15fa2fa23b3c29f194a322a086c01f021a3bd23adc29b23e91a9635280fb14311d4e6e78fff07963fea337c66f1d0237740cc8ea28e8f06546e7470f808a1c3c1e58c4c8e5701141e594990e1f1c3c90e437186e2037c5fe470b81ba0042382c36b008e0ef491d46d188121b422f1c40b0bc51bae2f9907287eb01c4216809f29da0fd2370c36f00d2451a368c23f0aea0194851919d29f91b3e11d82e300d2089234ac3c9190919be33781970326391a337ce1d032a3e92336c0dd107d19762a382f68c8319040cb81951c3519065818fa2871b1904290838c809f013c688464d8aa219262bf85eb082a16c22eac5450be61a2c2ea46418a8e1864886882e8c7b104c5e1461185f239da302c7a50b3e46a22eac619221a20b22c4c04500620f24925859f26e115c68c88769048915b62c58c3129a64fd423086d282c3153c0b084750cf114fe07d8317055914ce2ac83bf0add149629e88b91e261aa21fdce4b1bb637e49bc853e87b30ac4961427587f61024200840507fa3f1c72286130aae0f4c6e68ff907b2521c4aa9001251a0a5c157854704ea197c7508f27005e054429f85a112c90f661fd840508023f1c1fe8613079a3f8c1e98ff91b9a163c7d783d91d4214947fb847b20021aac34485328a7f03742f992a88a673fe46e68ea102a242540b489c48a4b011c1fe8613076e037c24b92db0e0e31321ecc40508023f1c1fe8dcd0c260f347f1804707a63fe41db848708fa40047fb85470d1217c424b83d9104a18421ecd0390f920e7c1ec84628a13034c01244e5857243221fdc3fb1c7210447f743fb87f63ef42058fee87f70ff41fd8e950c26114c01243fb87fa163c07c83fb1fde184c1e983cd1b863fac0a884e51fe61a1c274816903ee476c4e244e99dde4b22272cfeb1fae11ec2568fe887f7034c93041e18d420fea06cc03101b103c605d80f0816b078405a413b803204ea256c3c1205112ae2c48aec88e71b7c44a4191820e0642230c6cd09590fc619690aa83e7130c0f940b78b9602da182c26708c10bd61a988bc85a300e47ef428b87e2545a09ac5631fb901de26a88be803711842c085ab026a4c8c34a801b215a01da00dc6df0036469a09ac5ab0b0204d4a028076826b04d428a843d0b020a2c885844b0b5640ec93891ed08e6094ca418699201648b2145c4c3026901de22586df0b5601d409a903b08c21604134910b04a6139403b93230d2a18dc242828b2ab612046e38ac50a724acc1428a2280ef112c09a82f50dbe16ac03a903b0b02107421e84150a2a0b4491c8305237e4bac24886770d4e01dc198915f28110bd636f85ab207616048ca82f50c9a19dc25285150955139636f85ab026a40ec2c086050a7a1394367864d10361294a9544e58dbe40ec30285ab026a160427286370516145407744e58b56107420a92390ad90b462c0943705a20a2c9e79351276912de261909a8953079c0f481eb119d11ce09a851520761b7c2c086a70b560cb493892eb1aee0c1220dc085225504d623981cf271a4cf40e881f703f616ac36f8421083a10f420a844b247212a42c084612a5640ec20d953b0b1e4a4c94790c3096e3a1c09a8869276237fa25bd0ef283d12a681d858115b600fc00a801700324bac33b8d5d096e4c9a239d0e7271911c619e93d2851b127c4d34285850a0a3470581931cd51186227954a87f740ec984860104a6474a17ac5ab117246520abc1ef062e51bc0ab413d87fe422a072c905010a27b2009c0131d160394754813d05e90be601d80d301190bd672980131d16359457e8ea685bf0ef49408c1110450a562bb806681cb004c07281911bbd039675380e500263a2c6b291a9292e394a072c55100263a2c07283fd080616c42bf8e9684e3550403a91d884c311c46e0401380263592082c4e5080a3f4a009cea7020a377c0098ea91ce2153c01680e5008205841078e97052e394c032826104da3a7c1e58155181a1c1c386870b20421e0c38a926724da0b7c161824906ae205c1348e83017e08e418d8e57011e0ff493b426d808209b2130c1051bbe004c75480411d4e39c41308e9104e20f3ca4f42719d3e05a432f815512c909860208e530a9e083c01683c304c23a0c40b82c324ce1d5c2fa8c0d1d3e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec787821b00aa0fec9898e87113621b43a343fb9ef639bc7818d951eee19b47b6405580aa0fec44d8d971b22355c6bd8547006621a21fdcd3f1aaa34f46a88d432096351202ac87d0a4a389c32e912312262c8474380550b320f2c1fd465d9be63754706866d1c211496016889b0cba4f0444983cb0a49197651183cb1e0239b432e8f7891274f0404283cb122a249c656891890fb509443e88931137223489148939ed639a477e8f691ede150c434488da70e244a43ece091bb238fc7218de5209637da436ce4907963902434c19505ed219e00e8607215d050621e844b071e107436f90f526724ae4169814126a21592429c41d10a5216e07d835d26063f540e08a7b124a0214a0940e581ca24145688ae319a62b823a3cd630e8e354a429c6df0d4619dc00f86ab00ea0cf2427d369129d20fe59582688a4b187c5328a7d195a29b20b5c16b0a4915b60b5856c876705ac1d9416382d6058a41dc16b11dd0b460b582d0904705ac9d2481b82d651e240bc16b246d160e0b58582901f05aca3f480782d64f3a3f1c16b23291f860b595148f7f05ac80547b782d64c523d4c16b21e11e6e0b591be8f0705ac8d9477f82d63f223b5c16b1b8d19560b586548ecf05ac78946f982d64d12301c16b0c0517ee0b585fa8da705aca4246cb82d640c2357c16b11750e5e0b586d283c705ac0f1416fa37611aca3640bd82d61be43d4955a803f08048738075215a0cdc227801f087a135412c816b051e457c05e904d2191052653f8a2316662e2c4948aa71565007e0b590ad066e0cb417f948b0402439c25c843d089e01d4226844b0dda1dac00f8149072e1354261849104b21b2c24e8ffd08e619d420a85a90b56521427b954902de1abc29c94c514fe4ec44c38929156611bc4d546af91062a949c99391015616fc3b382d7162628043578b1e8ecf26f44d58989224e26ea365c16b27ce180a1cbd0ad066e4b220a4c20121ce12040b590ad0d2e1bb4100844f0896113403a90e7087a522c19b84d5098652140a4849d0c3e4acc53f8d5b1a9603ec71b414982d61a5ca4286a1066e0cb40a482590ece0e5ca4394f4872f47fcab941498d2e1a8419b832d05fe09640b59485097205241cb86cb11b203ec6ad46cb8d5e1b2c07d805716762752365c97313722a9c4c846af810a07a405680c90e3e1c6c38e87330f821d8c12086af12e63b3410e89928d5f07a407d8057239a27521cbc94f11d228dc05686c514761c6c0958396829311dca6286af16f624a451180ad03d20214064871d0e761dfc365819b029226a44c68aa712dd1dfe0b79057165d1b2e0f480ad069a1d141a48aa88d5f0ff43578e6d1aae398457e8e4e8d5f0ff49599461084a4b441eb86cb0d5e021407d8d450eeb479c6f0401fa15a006497186ed0402113c03a843d215a007c98f8023066e3c2c8e1401f82d6007c01186a1083a096405e93fc8ed70cb419b82590ed305aca14802316091d9e4828ae313da2b2c5538a9c8dc31b8453e4737a6764d82370c08514411b2e491891527fe23f2357c9df140e4ffc50d45dd8b7a443c1cb87c310321f5c35785dc8d8b07b48aa45e9941a17a2337c449279109ce0f782728c2307c42de80ad1f8221aa2f4c61f185e3082220c25912e10b9610d82e4887f07a40f5899b0162246a03bc1fb00ed0e3628a849286a307fc811434f81ba0a642e44307885a221a0b3c1fb02cd0b8e154840f0d120e32046c03d01190b266ac82c91d0239fc2a082e31ce60c1c30983b71cbe0f4c1e68e7b1fce39d429988070fc21302183c2e31ce6107c2098dd71cee39f46ac8e7f005a0b8c73982c91d02397c2a083071ca10b8e1718d588633481418bd03f0f3a20ba171c3171cfe0b2474083191bae103c171431985923a0418c8e7f292e394218cd2e10c210c5e1e48e7e860f080c2ad81dd1cf6120423a801308d239e2164cd59059206446eb42c99cfe0b24739855100fe192448082e395fa3942164c02d1cfe4b240208e5f0bd61074a4f8bc30b660f3431b8fe71cea4864009410b8216292c568831b13d90a7e220843e8423260c18f894083bf077c1088ac1063e2b1a108c325062e2c2a0efc9fd13ce0c6450141db83da1cdc8db41d58ab617a20d3c16b007a107ca70416b834e01042ab820f04220b8c5fd829f034e07540ef816b06a2076c1a78c9f10da50ec6498a0d060e066416442e385c6069c1a9c55720b1084617181a70aae41641a881d503b60d3c108886d053f0b8c0d380410d961b14a4f945084230b8c0d381d503be05ac1a99231069e448c743835128764c4c1088a0d0c6e2fc2108c2e3034e184c020829f040632fc5e7855b07960844a4f841308ea12042418cb90cde32c465a8469198d189e0328575228d12a62f984a88b2717cc8a344a98af21b8206dc14f01b50d5693e89ba85c7069c1e986c503aa145a11bc4a928663d8a0d3c237034e2f92137c5451601069e11b81a706a60d3c0d58bcb249a02c42c98bbf04de2b1490894871ea109be14f82bb055e2fb48258bc6846f069c137829f0356493405f8237192a493405880bf053e328c1718593188649641aa871119121e9c60c90651a69164e1a9834f057240f47a88ac486ab0a7c1618353029e0a648798975057634d211bc1ab249a09bc11b80d3182908de05f823685c7103469441afa3d2) (ReplayFast.packedGroup 6 0xf8467885110a1e0f04023926b073d0f8600186f119c21ecc681806500061bc467088bd0a22143441383e10f761f3c3f494c11a2611f43ee8c48904f000c2038d2c8fbb24f469646f1800622f401a86f11a46233469947ad88d62dda07ac49f085a0ebc07a85150efd1bc645e80030de2344ca6087cf0f46537469646f1800634b400188bd0a1a537420687a30fd214140ca8479189116c620894be8a9f1444287854f0f5e16c44b78cee8b63143c62a84bd297233a22a7c50f24c509ee001850f04f6153c1e983d1199a13e466e8fed17a9153e13d83b7000622f42a78d2319c20f346788d3318aa150c81c87ff0a65153e13d83b7117a144428785b10de233746778be7008e0e7c3d787ad0f9e1ee49028cff08265304687854f082234aa378c3cd19b916c637883cd117a09ec2d883b70a1e112c25e87db0f92530466a854f08223362378c8bd04f616c41db85110a1e1bc466684bd0fb640fc3e492052982339c67484130a9e104467646f18b620edc28789188b63151c2878cd7079a33ac7f68be084f709ec2d8466991fa22ea13dc27b076e22f401a80030cd21bc46784669806a103c45d879d0f4640e43f48c55297e33b22d8c27b006a0edc0018cef1a662f9c45d9089115d153e22183e78a22143428794d5172109ee1db88bd006a000c1e8866904f61e8c69987e9081e52fc695427b917a00d40018669119a1e8c69187e9081e52fc68d4003917a064400183e704f6153c2f5844b0a960edc28785b107a2305c6028fed177916c628785512a96303c2d88bf70afe12f460387db207e53422a7c0030896153c228857f0cf5153e2f588bd07ce09ec2a58003076e22b422589250b650f9e00183d30a9e000c1db8191117a0f341f3864912b10f9e1e6841d0a9e0edc288850d0a1e25ac6758c0519de019425e87db0fba40fc41394d107ce31a429092790d0a4e824b5c5110a1e25ac62a896f873e011c5f3496b883a1ebc3d687df0f725344a63895518e125662878cff19ce33e448cd26b18a9244663394d119a109ee13d81911806000c288844b0886284c32f8a8f146e022c5ca427b800622f428783d119ba33345ea85431fd9000e4778003123222f44888191180609ec6198cd9080e52bc3dd87cf08f25322001c911117a152c4828919122209ec0c888bd17e6304c001879d0f92530423c8c0a80070ffc2a585110a1a41f4001928f07c22ffc3dd868b0fd2140a48cc91104f623bc0c888bd1232152c4828c0f18260ffc60b89238a1e0f1425e929d22f124662868c031866336420394af0f761fa42828199251e32ba488c27b11de19340c888bd180e334461b8cfb12221a2c9478cb284f723bc3268191117a143413d891919a233eca6e840d1245233628788cc923322f40c8864d11de24642a1827b120a25643dd94af080e33624acc27b1232150c48287e9127a33624aac55112a717ac93b493d8a1a101ca55427b923214442868c03180e24f41fe906518261e743d1816d207e1fa4a6883e107be14145fb80610ae6065c11a8bff05c20bac13d8bf8927b24f43d1813d182524f62f587e90b661a142818c129233305c48c8cfe9247248c3d149258d0a244467d491992323372491c19529b124662a58904922b14345ed8be3080e536a488c50d29ba1034a344905880635fca57490187a2127c18346f187761bc247ed08918a923be20e8612919b0f1498886688a0714341ff8502917b22f469d88cd0322307a466c8cd1a0a22f43268d3a919b23f446688ef0c263392477cbef080623ba47ecbef117a34ec1fe8421083a105460f8ce51a0a23bea57903f0f3a46a469b48cd888622f469d8191183e1444286844b25ea01d44668a8b1726022c51a48cd917a34ec2a886490322307c97a844b1a0a2fbc2889101251e34bc87480131956101c0a789ae917b233422588bd11de34143d98ce505f2307c207842d0a22315c63d823d1505233645e88ef1a0a1ecc67282f9183e103c21688cd0b1e14442868b7716d211cc2268b7d16f2167453c48ef919a23bc6728549115a10044558c1f0f721e8465b80d3004a004a477c8bd0a1a155c02083cd07260d4c1fe8c1f296634bc3dd87e90a0a06540cc8013251a3322466c3b71a6e23341a98ce507922fba466cd370b1e144460f8bef07960f246938ce50c7a2f0c23a8d051a2e3fc490294ad002522f667988bd1a6e0f0c5f748bf806a22ea45ecbef0a22143c023839f0f5a1ee445f8c1f117a22ac17c8d04917b22fc60f85110a1e011c1cf87af0fbe33942ab9045117922fe288850f008e0e7c81c879d0f5a1ee43d787df005a481468288bb19ca18f445ecd27097e055465548bb8a9243b2457c5110a1e011c1de839e91571004a5948a180ae1b148b381589127143c5a7850d10fb2d445aa86e503e521b695b8a5115d6168457f486989aa45ca341c747075a1b4c0be868290cf3f2c2088fd0822b07c408a48539b5a214c1e28dbc90a7214c1e083bf1b61214e6d58fb48e8f1dfc1d7466daa6e21ca2eec12b0bb916662ce80c7048f091c38e45258b7a452a22dc21b04810e3e36a914282d714543df4141a34215940b5405580aa18dc964413b9c42441202ad20d071e113c03a801f0dbe1a14429829702821134225843d083e107435586a321ea4ce4198866504d2116c843928d10ce0ebc02082af0986)) (q (ReplayFast.packedGroup 6 0x1d497a8ce107de2ea45c9859b1759178661985110886112c22986790bc2289a33cc5110cf212f447346798a22022c04388f48bc3065466c44bd8112187a1f7c17f0d710f66283821918660f7c00185110a1a143c1ec8cd9032a19e450d8a1f1432112422384070822334467083ef0a9a25b434d867510090f661ec821919b2141c1ef85110a1a07dc0d8817f16ee10f42168b6d080e33421ecc21919b2141c1ef80030a22143403a81f7036207640bf8b77087a111c5b685e10822338210cc5070432000c3e681b684330f7c10c841307b212f23e6c2bb259119e6225888e897b104c1fe8c37295e1eec3ef80030a1e120425e8c3e87b30ff4001847b0712223c0ca8d0b19f6537ca54421980060f7c1ec83cd07a611ec10c8bc117b22f74a5b854e843308642588ceb0b6352ec67444b18b621fc43d794bd1a110866016850d0a1e30fc61a8c4518762f7c28e821918590f6600185530a1a143c1c9847b0902006425886791782310461d8c3f03320b243e68c27056218041ec829123ca41845bf47cd8a2214340718c6d16461f3461a87b90f6630dc456c407295d19e60ca8d1b17c652ec68544b18006154c288850d0a1e286c50e8a1f09620ea43d98678911f144421e8a1a904b121c666480588ae01d421787e314391f7624280028c1b121c001454f98aa16c45f343df87be2fcc283d03d0005127e23f800287c317dc071925a87bf000c288850d093e300c01b83e107fa153c60d8415180e141c6078477181652a43e687cf0f721e8c1ef851b20f9141e1f0854f18361054603849f1806304c287860d204a1e8c3ef8507097d183624f860d1805153e24f8c03006e0f841fe80030a1e0e1c3ce87a30f921f7ca548c0b08ee303c2a784bf0c1b0f1460b454f8006127c601803707c20ff41c3879d0f9252a46058477181e141e0a88bbc87c3127c601800303961acc1f08c071826153c3ce87c92952302c23b8c0f0a0e306c13d840b0d1a0f9c99e8449088610b44498c05229a0ee4490454f893e300c01b8c13184a306c283c3e1180e000c2a686488a070f148cf43e19826000c24f8c03006e0f8460d854d0bd649dc5fb94d10f761fa49838502893f000c23d84811816303c5de94bb0796305a13dc50d006e1524205946a834b0eec47e92aa800709ec28380031836069445e849f181611d46078c13124a301c3d98c050fba305a24fc8bd0a1a09ec283849f17e6417c3e687b90c1a06942a786128c1b09ec0018507183606941fe84132966301a24fc27b0006141c60d88bd093e302c2f894c118261f2434388252742305a2a7c27b0a0e305c0d288bd079a0f4c607854f1779141e0d2841f1786000c45e85071a46346c49282f919f1141e283888f034a18341e683528c1b22f430683cb0fbe201490e87dd18b5223e28387dd17b2069400188bd0f662f8c5ed892517d5141e28381a5000622f46998c451a3e34ac4928cff0f6633bc408cbe70fe3143c0a883c10fe216c2283c0d30a0d153e22c83cb0a9d1836287888e8b63144428794a08a0f18340d2449f88fa069649188ad0a0e00c440880250a0e248c0188811115a000c45e850d12b225bc2d88919207e1f244b594c1034a0ff420b891120ca340c69687a329a21fa463c8505031a41520d2c811000622f4288850d12ea06946918d131202127c68183ff29a20f7c04d8c790ae653324bac0031a5a346c68583e1120233ea4b7c50712461e744168d2b1246141c0188003117a0694699496b800622f467681a519e1256600188bd188206946244507915a09ec00188bd0a1a300c6708cd90d0e249466889590fca141c0c680ce92b309ec60188ad004a22f43e494c119aa40e413d8c030006338466c892519a2105c4918959199a240424949598a2241d466e492392462f52492c4052949248e5f18003117a248c01b89249247248c4568025178124960d28bea915b22b4069892384f62ef2456c27b115a248a0d2c54b034922b601888ac9247034c6014919877a22bc8449112922322f42a5907d0f461fa41f094bf1a1633ec6768d1b07a203d2456c0d3102322f42a5827b0006306c60981a588160694a5f47eb80e201bc48847e7806200dc5e045b18a1e3fd40a883c7253d0f8645587b5273909ee45e83e10a8e1f9c01a840f212e41f43d187e90b62342c3f388bd07c209ec01a8547081e41f43d187e90b621e7481c890519f61fac68d89231a551fae07a8ced115e2f8a3f3c3e1117a22b448c87e7124a104c67d86870b621fa43f5881110564944635895919fe487c30a8c83052e0aa49118cb292b322b448c892508261f9c23e8c36924b246413d8612911f0f2c25e47e7915a0f8445e888f19ea53043e687e70b6233ea447c91904f6104c30944b18986401436081f2895f12c444784ae923322f41f0891919aa53043e687e70b62336248cc8ad19a20f8400188bd0a22143c66c8687082252fc3f4881124a2319c478847312320fa42358ba6923311ac5ce48cd904e3162456c8bd07c2102428892050f761fa4a5f8cd90812144490287bb0fd252fc3e794c10ff2151c685847d18821b4465d92c9055e321c3ad8ca0904f1444287939e8de30194288850d104d0f8600183e11a461bc467085110a1a120c6248d2d0c7a340c0328827880e529c49e43e180060f845f547dd8a1e0efc48c43e18006) (ReplayFast.packedGroup 6 0x2c404d406d80da000a035c005034a12e4004809500d6038c0d1877f1185038e00280950162002425c806b0137000c8a7860d00db11fc66a81bf0f761f3c1f085e1190101ae004800300d601c403686cb08fe21a405885110a1a143c2798a39174624cc2238517267a10f45d986df16be026c5298bb4812b002407181cb012a00920e5c003057a0a3a071c003039600e6243800308fe00e466a8297056e320464b80e30bee0f843e9877704f20b0c62c4039801200e4001847f25e6495c66a8c81100a06fa0e5c1a505a200220d2c001104a000a002c003000a11fc00480d3001212e40d281cb1892110c22580051882102c1f341cb8896555a0e4d2e10f6a22aa0d2cbc1078e000461a800508b2144428781a516ea10b421e8c3703922daa0d2cbc1078e0014288850d0f5a2f041e38001186a001422c850d085a10f461b81a516da07261ff81c8834b11ac002c507188a141c5e087e718760f1400281551859001628784bf0a1a143c3ed87df0f921e8c231851d070900061ca8001000a06940e588530a9e40e43ce81f317ba20b468741f3893e072c3f381a5000a0e54429854f20721e741c285451a3e204462241cb800a069466b8003000233545ea847f0fe230ca0e4cc41000611fc68541a5800611dc0d28005000233541dd8d0e834b000400281a519aa072467a81cb0a921004a6188af17b9072e00481911a25072617c8008838b064400441bf80120ff4210841719c252cc66841a588ee000a07ac003057a3122002c0030902000c000848708f630ec68487f117b90006004800308b20014000855301ea121c82c8c3f076e12c45f040f58002032e240800280030014000800319ae032c2428c3281970004a5487cb0f562332002c001000a1f2c3d5882718b200143e587ab0012000c2a99059076e153a002c0010a22143428794a908ca118c005851f074a1ebc3ef94c7077e31141e08003090e2f52000c5110a1a143c07a83b900021194231800501950006288850f0f961f3c3d587a3073a0e7c28c800081eb03d43ce90390f9222bca5481a481eb143428780f52952119423180050a3a0e141dd83bd17c21f7462240f58f961eac45780f5034b2f8445787dd178103d63e587ab115e06945f340cb8016147491e839e8013141c10c8009019630fc07a83c5188903d60df83df0432141c0658c41081a03d4288850d16da10f45bb41bf8a0e032c62283df0432141c0658c41081a002461f80f50de2144428783c5117a30d40b7842d16e9032e00480cb02de141c06583ef037e113421e80f500124cf410c83df0d7614442878a3316ea2d640e48ba4819706fc226843d01ea032c004933d0de208641ef86bb0a2214344788b7716b62ea40e281c98326065488e83c51a35071610c83df105e1e8c3f4840f0a1a14148ac8c72837f0f7c10c80f50196103c0e28447089206fa0e2c0090a0e08641bd83e7091506fe1ef821901ea032c20780090de2115c21681bf07be086407a80cb081e002499e88930a0e143c04d8b9907de0f6451441bfa67a224c28681cb0d6647ac7ee816f16da26c458c892d02d70b643b840f580121bc400185110a1e110c228844b1e3619a41f386791721032e37882190006032c20a857f0bce03d469581a519da10b444381f3251503d600480030de210542bf85e7222e08641ef850d0a1e10340ca8a2b02de28a2065c00907be086401a850d0cd234b46918d33111e539c28140098de20f7c10c80350a1a239c20680090196065428287e50fd21f243d194a9105e422c1c083b701ea05ac67740f58de233c407a8d128197141c10c8c2317822bf4622400987be086420684b90a0e22f462283df0432103401a86bb0d6e144428681c5037e07240e5850f032a14143f287ed0fd240cc81c87310e321e8c4578827105e332c1c0851b0a320e94004800b230e023c08180fd01961c7c38d871d0e6642343c48763236e093c14c82a305ce089c12148e78a0e310410c800317c611dc68594a90f9e1e8c4168d2a917b08642a283df006a0eec47e83828de30f7c37888bd0de2141c10c83df0a1a33ec61b81950a0a1fa43d1908b19fd22f6a5787bb0fd208641ef89050a8a141c695893d188922b62a6869b0b521dac29e43d987be1aec0ca819319da0f6488e488f8a0e0f7c62481951a59201681383e08de308641ef8403081a33ea33cc5110a1a12bc216816f0cf2145c0e88cf7175519e6288850d0dca2eaa0b7c1f30d8205ba2f3c54d0d36179c2d6466984320f7c207840d1a59178600192df208e1444286850f08fe12148f29061087a2e8a1ecc3df043200d41dd866884330f7c10c83d90cf2104c4028003090e17845e083cb090230fa2f0c0030bc2120467c86f11a35201600184871a5631143788cfe8cf30f6410c83b70c251786001848707960efc5e08bd90f6624521ecccdd19b208641ef800307b233842a685e10f7622b43248cd08bc31f3c2f08003090a11dca728c3282df1afc0b743d999b208641ef80030a1a10441ec87e90a0a065461984850bc3335c1e58bd487b30f7c28887bb240a334410c85e107b22f522f0c3df19b2000c6578199047e40f404843d98eaa0edc00183c3199a10b415d8c5924ce0b0496683d9192d05ae20a842d1c624ea40b543d98586320210cc3df0a0e08641ec85e10a221434221844b08a2))) (q (q (ReplayFast.packedGroup 6 0x225c4a586d7056d057626988971296099c47284511432015c0f6933d088e289c824871f0e6628644a581db1422252c13388e51432015c139936f13fd049e51781270dca098413c826b08a62864516829f1422225c4a582ab02ba38d44ff415d897604ac0f782d90c7e02943c987330fae0df40ae42ab84f209ac44b894b145a0a7c50881ef1c6a27fc16c88470b7e0aaa13cc897129628b414f8a1104f20b644ff82db08aa27ba13cca2d08a6286444b894b053e284405287970f8a09e44ff866f1452096c22489e11d9a289a155c25b13c109e644b894b053e284405287930efa4634132c4371451098651484cb2835049e5178a2d11ca049c50c84db112e252c14f8a110dca21bc43884cf17a628a44ff82d9014a1e4c3eb877d231a106451885b305564cc4a98826104ca054413c8d9485573dac24c91571eda15642fb85970b22446a093c29f14221b6444b894b055a049c0ed8af70561076e25d91e31451049e51882ad112e252c14f8a110db21b9416889e1024e27fc16c8af7014a210c25d8791144e28a43fd85d10c8a532c1cb93df0c1e1994a98868f0c3d049e508939b0c8e0b4c1558a29024e27bc25d82db03b50b4644b894b00ae0a7c50886d901560ade8ee82d905632f4c4ff42ad912e252c02b829f142207bc36c84b909962bdc51489ff0256076c16d89ef28ae28c415589e10fde16dc3ca8e35226209f437142ab942238d4135827d14121b8c430947b0f1e289c3c482e51ded0a7e100829f04fe28c2026c4df0162115c1ee84e10cbe441c243804d07a90a7e12c82630c3e278447280ab0b7e4d0440f8723112e252c362921b14310a1e25c933c84f70e2c95c42798b3a187a132c3451cbd098613094391421098626b865f0c1e03e44f7894b05b6106442580a50f261de4156424f810e0452121c5cb0b9e4ebc33f854d0b8d089e244860321610866a768682839b07341e383c51ba107367e683cb1b65072670083c51c19071613a8fa8832f36bc4da40d591b212ec49a40cf8a9641f205ec1970df2008c0e4882281731b7c35440098c6602f406782b10d421f346a0942b05d60cb406a81c500121944366864f283206ac1348257017240b205ec2b1017a033c3e68d40817b18cc3e681c500121a8415880cf0c0250ac1759419050e1a7434b864f017a20a471091c503564c9c13083eb19f9071631980d50f9a033c15886010b8623041ba942a81ab033c34e941a817b0ac406790610c0203dc9d6869d0d2e3f743b5865100121a844148633118a02f42e6878301aa09a2067c0cf038a180415888290d3a1a8434b82ff04c6073406980d501a24b0c8cd81e306660b2c23b84530f52049c17080b104ce02fc25c8449089e161c24088312aca00ac86584c90d4a268a0f9cef708ad033e90686010d4207cc9718019275a466c06787cd084a0864218842f04ae0a7a10cc6010d4207cc9718019275a01d415884852336033c3e681c509721a7434b82ff04d6183c2aa81ab28e609a47118e9d05ea112c10c94f501ca247c15587790f262124a968f731ba9086630f951b093a14e44ae885b14d907ce0e282b10d4201d410c92af0f9a1804414869d0d2e155410781ab002e09a423b928511823bdc0f942198c024eb4011801905620cb483886a1019e07141b188230ad20724350863304c907ce1fb948e838b180415881c50521073606a80d11045072e7b28f531b2a12b473740cf839a0cb430082b100ea4c7c14881cb05d609a434e8697250a556c46280cf0b19072e0e6869d0396002440085c52ab5072e03a81cd263e1804158829101460bac20b81ca839b18041588075263e0a4a0e5c63328310726128822e838b006497141bfa3420b4a0d4c4330759069691a865283471a845518637241d045e08b90e0832f094c9fa4001800211ba07ac0010699038e0009144819700043a2409f8002073204dc0010e050256000872680db000435e403980021fda004c69d0d2e0e5a002d3491d35000e54088fb00ae259a000c0030aaa01b401c800501962f540018555000a032c64b80030aaa00140658cd9001200ec17c819121a600046688ce119020b0c20294b30ea2499a036c00900064acc81e806d290e0be40c8809b1982311469980951a55026e1e4809b19320724653409b879200240019487013e072466280f5013634b204fcc37196633ec04dc3c90a8a053c15181970fb10256346827a80db2f9c0018009290e00ec2a28bd1207a4acc869819117820a5c5e48beb01ba178c5f140018002002462d806b18b100160028001001233ac0358cd6807300140048d1f208a3372002c06d000a00e401b80090a1e02541e38151097e1f7c3d183850a920644699409597ce01b6002806d02a2054c5e6406d800a00e401b850f078a4a7c2814039800a00040048003007233342a99059076e2f6423d85b0807300e45ea803919ba00140a8809b007203e400480030a220f2c01d9487012a01b40df8cd1085a0fd405889a4813700e41db800517aa03e40048003012a1fac0df806d19a210b484984530076521ca76809e812b00140a8850f29621eea036c06d038a3382036d4b3080a336201cc00900da000a002c0010012000c0028039186630d4036c55300d70f3482c4039800a002403581a90072072c058860d00da028a01cc0090352000c01c80090352) (ReplayFast.packedGroup 6 0x386c14b8dff056637d46a383cb000e378a005c16d20420b0c997800b1f9d0bd601f816885cf16fc055901b22c20932158c02d0a82189a003c15505860b743c0878502da17d40038c0c85473934416427b855e488a0bdc4d1034d05d60db90f7024d04b604384bc812b3bdca05409380460bc4149408da5d20bc4914406782e60214065405d824e45ac30f40479e5e08e476c4013854a0a8c00940439b1e3dac75b8043008e3db402e8f43034e23ba02ec043008e3db40c88e0900da3da2021cf59008601743248f6c80bb3d6402e82f91c11017602e80c10186019a02ec02d1eb2024c022808d00ba025438340478aea011a033c02d0a82011464d8f590126019c04a87070f3a1ffc02f88bb1e861ecc7a687b102f6491476e85d706da00b42a0855b008a080c0318577228e1fd41d0875d214e05d486640959eb2156c81c902124da092404a8f430f663d341b690752442452204ac36b24420252033c07f0b1e019c7a193c715f902562c58edc80cf3d642a080450f663d3403385d729f636e43ff85c1242d019e7ac87b31e9a326c15885230a4200b40229039204241d48fe8fcf24da4524097823d00ce429a049c3c307923d343d98f42811b00b47ac804500ba07d43838f43207240843d9926d1e9a41d48a4919300c61f0c3eb827a808f011c04982e70ab6023462e8f42811b010404692c91c1208fc79a92e3055e41a47b74093808e0b9c1b785410ab6011410180430e921e948d48f43011a4b24704802d00ca08fc37f8f35251a0abc00180dd1df9011e173836f0a82156c02282031936024c3fa87490fe61c543dc90770f4a1ef42d291a91f9e175c7a1808d1c1200b40328047240a314437f926f293602b421581e902e604b404a87c68127024c173c40905ce3822049cafd1e860234704802d1ed2024c7b785f10be64b247b08efd08fa0abc4e442e7880202347a142b18a820ac2023c541040600b4032840905ce0ac42f7804706da40e481f86ef08be47f4a4d80d71ec2125490142e78a82080c2ac83c306da446a13dc0472072408422f91fd09323f3a0bdc41320a6162c2138a9e811b3dac2a0858f0086107c82c806b08a63d34012944906da011c0018edd005e0814046931d01464b247ac806102f6063414b837117fa3d8406e847b1dfa3da42748f231ede0abc20286871e6a2d5c18683031511024e0328487000606540498713207e493c23d8f6082bb132c8ef40ed82ba111426280ed02ba122c88181d1074e09ec0d38633117202e4004955b0c6e073c9ca86df00ea129c1cb858510e90576262910303a20e9c076827b079a0572076c0ed098a069c15c878a81db40f4262910303a20e9c36f920d00ea069c95c838b01d909ee36f81a704f6124a172c6d717710b464e08b8b00ae24e2163c84f14450afe1e78612856f01ec9c48ef285572b6c9c59334853b205c34d85fb115909ae1da9288834f114c2a885eb08964bd436f933d0a2e09a40e98e2482bb11ec2574107806600bc6a340ff8ac6338a038c9c512e643144ca40279b2e3dd4001802f004e184c4778353082638447af819500ca0dbc03892c91d7a0a5c1578203008a1c2c5fe407180063dd470881951ef615d40178f3d0d5617e40db823f053a1c4c81f924f1ece11d40b48f6f02a22542013c00307a63dbc0a883cd1eaa011c7ba83b7005e3134386872d25920a5c08080ff01ba3cf41578010800739b46ab80271baa000c7308e6b1c9e01b62068afc8007009c6ea8e6b0aae010400188ef0bd610743248d5707a639b473285b3041e39a4998826b1c9e101c31b81270026057439540038082155c0138dd51cd630a473784111cda15046ab8003047a08fc1078e5f20a20abc72786871cb2080c2ad80450be601c4732836f00ca15d43a487f30e9a0b1c38087bd10164814a4d93470b46464427385bf0bb21dbc0364071804e37547378003047e01042ab820f20a2041c7364003804e37547378e6d00e21f3400980031cca041e31e82ab1cd1000e7378e6d004e37546ab80710f9a004c7358575000620d41e6880d1cc640ac8904071804e00f2001c6131cde15d40138dd51aae00b473580130d0e20d44058813207e1c5c927926f1cce02fc23a816900aa000a01ec2850121009e0c880271cc239ac737840b1cda393c57e8d56804f0d4c0388e65083e39ac1e9803d004e004c32f81071cde101434384731741009e0388e65007a0f4c73483cd1cc6355c736841f0aa611ec73384f124f618b427994f10cfa073c0eb8027034e39bc13385ac807b00f40838e6e807b39b41e68e630ab20f4c7348d57076e0dbc20f803d0a8215d406993671caa081401394f123fa399c24a909b08f639649128012804f39b42a083cd1cc6009c6ab42b18ffe4852038c071083e00f437a42ad857642d2155c5430f66104c73183bf1aae011c73586870a662104401903920ee2074928842720a6395214fc285024d09e616a895684e71544aa58e22800b18a4002426b867622743c586372876048415f935f09261234305855701a6108ca248e2284cb05c410e8fe084c3049c4af899b0dae10fc2ce832722560214469825f893626d20edc12b03da015c9c1415d810a2a1a093ca2f024e099c47284511432111c51388971296015c0f690490e361f0405684d302ba28c40ed8a1104be2784766826483b7)) (q (ReplayFast.packedGroup 6 0x540a0b7c4c302dd0cee9e993b486673ff4249432d847a275a12ac23b04a9055e16d81568563293448342ab85560172156c12d11f2022c47442ab825a022c4764261a1322a1a12fc6b528b908d612982350ce60e5a015c02b136e0aac4d9825f136a4bbc130425f84be234c15589b3005626dc36a82ad024e17f44af859d010a462422042ada5de26d2015c02b09a626d2015c95f055a266c15589b300ea049c9aa87970e820c6c21f82b10db2439c63288d3010a3ee40e1819b01f20e3401590f5266e26d2162c6db098d0ac631489b4855b0aac4d9826311a62274093895f04b225c4553898f065a42b2155c9b5044206aa151c4db034d0a360a8800284cb2f0c6e44239895a380a110c61307a6087e99892c880df008c0378f0e840f4f944e242058b360e3a0d7c545035d07265b293e5138103ce0f881ed133903361af913105c9020e4a782db142901b629485312a9101a62f8849708cd011e36d862f072d0106846878904c9000600085eb0c9a00c40348817207a010498b82ad019a0aec350805f0a6e00649c5932728e619148da8365101d0106034903d000600042f5881700620104326901103920a34142804700da3b5c102806309de020c06f80dd1e663be42ff82b501e6023ea39923e81070dac01986f70df61bbc38a872d0f3a023c07e8057116101b60e4806d0105038606e85c880db08e40368ee080d30004018804100d2011c020800100d207240168a050bd600c432690110aa20384001918b238a0a5c1108083040e17cc10f428da4ea3cda10fc54b06d641f43ce87a30ff2186434285af0ae61d342ad8f7081c301a402081c901c2020a0e4cd6f04723612070c069140a000401880410c9a404483287a30fd2038476b8edf0d164dea070c069000200c4020864d202208e457e8f3881073aac11c8eb280d3000401880410c9a40442a8928d000601a40ca8f451b224f0457e8eb880d300042a8928d000600c4326804100d207240708083043e08841508f791d7a3dd40368d96844335ec77f8f0100da3aba10fd5711e95020e00080310aa24a3432680690082072404140e18aa21a14946901101c2020e248860b010620a488c40e1800600cc07041c98d0a000c0199011052e0abc070c0e11e8e3d2c2148efa80d301040008551251a000c01980310c9a40440348297055e03846c38f411db23ad477d836f00ca0814022885c81c3000c64e85c901ba35ec7578afd1e0101a600085510bd651d49f18031251a1934034920706ca206c248849309420aaa034c5510bd651d4326938b00624a34041849080bf154440b82ad0d424f5c32a4041800237a40188e01008238442a5805f008615443248373092601a43d187f9238a37cc0708297252103867008e110a9647d2034ce0103920dfa02fc0011bd200c4020864d1c163844700805f000615448c5928d1a8a471470682971bfe17546f9405f9a8a38047058e051bd238441b990650f3a40fc8fb8e0700d215e41f1842707ca138c81c80370a9608142f5805f27c6311c1468fb71c0638342ac8705154247ea02fce011c1638146f48e1106e641943ce903f23ee381c034857907ca138c3d187f90d0a017c04192d31be5020e157909b28e606e202fd0650f461fa407c8e0b050a142a020c0311c02153470586491c0a0dcc0208d451c0238348d4879d207e47dc23b8e068083351481e80431ac20f1c3ba4031883a00ae4778bc3034d0006a7c802b0002380496487cd05620a5c15782b91a8a2f0c32e8042800300ac6a280410056383c2a4836b1bd215dc10280310792020caa1903d187a44542ad80450b120ccc1b8834d24da37cc10f85f3058a1d348a3870701c2000402f408380820f24018802b1c1e15241b58de9040a53e40418221187a4b8c00c9115008a0a8c6f980dd06e249b410f86ef0f3a0cea1b8c3c9006215243ab90210f4a0cee3ff83830b3e53ea199c3c90a92499c3a786050ead0a8e80a82c103a9088601580410792020c6f48e0f22261e741108df306664452110c2a10dd5020ea7c829705760abc61e86eb1be50106706802ba9f2010461e87cd05764b8c81e92d1003200ac00191152a8e53a40418ee1047a3dda041c36b008a0f24110902124ce0b0480a8083047a53cc06e8f0284431c1c19d408387920114101836b1dc63b4c2c488bb01ba020c86f4041a9f2183c11092d12592155c02082b1052e0abc15c911507262f0c00183b707f6010c11e8d6f0e1e3b82110c22106ea36547bb83712a86454c16082a322290dc61ba837b271e3ddc889879f20560dc21bac23d1ade3b8420791a90f3e40ac1e48371a43a44521a6d1530582499c88a42218a9600d41b58221081e08f46b78ed3040e17cc77091a90f3a44542ad86950b2a1d32110cf030be63b8c1028d950a9600d41bd836b1eee4e3c88a887b008a156c110874b0e9a1c4419dc79d293202241c14333a042156c93389c7058206e470342b1a9f24b243e68413055e0ae488a8c3d0006080c1588e0f1a8a38347028de91be6517c2a3802f06de01a406e85928563080c0198333047a3b846b78ed31db603742f9836f05610cce1018d951eee3b8c7818f5d0a860374254430d8dae1e64348409181f2065404843039526259447c93a314fe076c547416da8764b22003c0071a8e0b246ff8e1b0a8600bc0ee8de2800f) (ReplayFast.packedGroup 6 0x24e133891f228243e4366864b012601da16ec2ff110a1b72133ce87280e186a131c43d16f508ce2808e4683ff07a40f88a0e83ab07c4439912d209101f603e85812a910086010941107923eca0dec2af2561060e1048c3882c319d41134113a8ea481a04fc171013d03fea968ad081a71aa40ac82c8817f084c0be811e816b511c2ed40afa8462d9a053cd951b0e0dcc6a240a5805603ec0934079889e114c30980bf089e01e413383510b6501e605f80a5015e096c06981ff089e099c07f8513113220c425284a3014e02d403c81e281ff02fc21b80a5015e034c22982630892214c2b181a104660e0c0e640bf814a02bc0698453089e02fc07f8899060e20c207fc0bf015e096c22982630892113c13385b3246a174c4e880750dbe0eb407f8161072e201c33b90ef108903fe22784d313a102fe22784530c25029605784530892113c05286e50c2602fa052c263089e02bc12d844916aa2a1c05283a506360c7409380751741029622780a50162098ca398b1a814b02c4227802b04b6034c131844904ce2a1c000821b173e03fc0528b5481ff1e3c8468ab723222e5205fc43709a6214c86386d2815f113c131845301a6096c05f8aaf08922da42e080af01fe099c5b78b43016229dc8e380750dbe049c9aa831b0f1e42340209191165a086c0008b71064a044a07fc26716de2d0c058802b03de185c87d945d161a2dc408982ff110a0c2c4b440bf84c6114c22780b104ce02fc07f89d10a2616cc269891f02c21d9ca2640ff817e113c07f8bc3089e274207fc0d3034103462698bd2817f113c229861304c6096c069844901620684418837d07ae02fc307849b15663a1c71484f9058207541ad40bf84c6114c069844f01a211240ff935d0c2620c482981a101623a1c48f80ff0ac608240c180b10c260684743891f06fa20c413380bf037a13e41bf82dd2482471c76741bd84ce0af415d8637244e06f437e43a5816200ac1338ab717362d545cf8b9503de1b641af93eb1d990b7636f84730892113ca3b86a285370b0c14d8c1d24120b7212fc50104bd0d6e1ad8b7a8743103c68c41a18342265a16cc4b709210b5e25c865f15350b5616a89eb12820b644f342d585ae251c16a894285af0b6c16b89fc8107020c24e439f83ae07645664393a64a396c1c9439d836e00ac0ba8127050a055471e4393aa922b1214fc997053d0e0e05882672246167c5904373a2b235ba1b4cd85032a4a3c001434d8182066a192c62b0cee22a2185c6db0c564d243534305a702230217ac5b30346028a0acc3090cee084a03dc4bb02b101ce039807b08710b1e98982c700850ac60dc904128e62902040c3c101024302126c869005507f68849372837b17a4a858212834b0bec9be857c833b0bd456d4161889e06741828161032200045438bc3034319341b9419d82c243d424086c70d82130c227844901a61b4c29c917682c3098c0b08633033a06848d0834d0d821b1c240863701622b1448f86510052113c1d980b114ce099c0e4951b0b3e35d20d0c6c10d8e05840ce84810c6e02c435081fd158a247c328951b08921b4c182819103f105860ce80750d8e0da4261844f21ea098c18281a50c96058419e885100624a3c3269135066505861b4819d0986113c87a8263034a193c36386c108921b4c17f807504ce0cc40de825b03422e2c1338a3d173e099c07c808b060a06446a58e2f1bda058427e821d167906f62c780b1037a093412d8a43156e2ae4778852503de24fa126c25b155906f62c780b1037a093453f8b71141e2d14592821d011615c2126c58f097202c415841bd8b7e51148b790dd1032187c0de81ef211a093410e89448563267c5b0838316b906961339043034906861338abc833b1b04a0d40f9952e06840ab896301f229c416d82d914a2115452e40f98562067418588f702ae258c0f38a8501f22a44095921b14fa12ec02b8a5f0e3e1ccc0ac80fb14a20c3631886f28617126c54b41a183420c2c47b852f152d0c2e0d082b1033a2a140ab896301f22a441858a7d09a20c9454b430b80ae272c39a85b714bd068654b8a9909a61bcc3188a5109360ac40ab8963033a2a1447b81a1267a29c2162c32f11090ac654b92ef0c3d071e19a90ac833b06742258a7c833b055c4b180f91522113c21e88f703b62a320abc897152d046e280811a81f3055c4b180f9277e055c7cc896281f3055c4b180b111ee21a4266861f03d248340b78a99152a05cc27f939514e20c2c36b830d18be183c07c849282af055c9778a9682af187c0ab8a99272a29c418581c7227a1e443fd87970f1a1d0427f885909d60674307845901f2130c24641c782de2a520abc15714a22a5c31582c482af187c0f3939506a203b453888f714fa0b6c4e7835900ae1e5c0ab8723038d0aae26c90ba80bb017415582b086c70d8c134438f8aa2206a1c2c9c12a022592130c87904c108160f4808704090e0e05785dc864b195c19242fd85fa302443a43818a021a4c18f89f686fb217c1be437f90ce38b21becd4f1c2a373a1bac21b1ded001e70f80071c2d05b60b68a3e84cb06ac2268216826f099c09b85ed04ca06aa192c1a72a0d002e14d800a812301fc0484301864a0c020edc4bb03b5043600c810c80f3160c03c406f802e01ba172c6d905c90dc61e981a6835315840d4434d8012)))) (q (q (q (ReplayFast.packedGroup 6 0x4acc869829701c235f209ec1c51ae200dc6c28079004a0b241fe8417083e368c6ce8d99027a18e43ce903f23ee367c0c88da91ad206bc23b8da0838b361403c80250592054c01b9449265a41541fe84211b32063403a8da31b4e15141a78d7d217236a40c8c68705d1054e03c80250592054c0abc1911b4d054e6c2955d1b52197c0d68d991b461a1c20582e8829701e421082f4828f48146ce410184ca011a07ec1fd0055036e2a0837b283e22fc3cf902b01b61c846b440db86f6507c0a288bf0f461f7c207854106ee01142608ec281af07dc0bf92a6818707b40ff88691331011e5c584d325de011c5c28897267a26a45a380b1171a036c06b8b78808f011c5c68b8b016318a43794047820202c44d4804716de0b3c51080fd010e030c5a340b1808e2dbc44b939710d202c45a34047859e10f45bc80ad0202011c5c680fd168e35240a340478cea2e2ca8384d30c52196402341478dae1b848a64101a5de2e2a07ec20104b5036e51081e709fe05cc36b831f227a01e43cb89270e4602b462f9049028e0f6a06bc079124e07bc36b868506ae35241af87971442046c21e8b6e818728840f786d70d0a0d5c6a4835f0f2e01e4493811b16de4534056843d16f102c60ab8a20811f05f435c408182723442030c541005a077202cc3cb2651014e89a84ab29a6460201bcf3900a63e1c04780b100b20b2401b80611f3e0e1c3d387111b4a0364763406180a63e1c0478059059200dc0308e1b1f4630943d387310102036c6d24081811e014c7c38059059201843208e1b054e3eac04092c10185020602c82c9029e3692030c0811f46023c0298f8700b20b2401b8c250f3a40fc20b8f9100fe152403c80611f56093c77591f7018502060588059059201e404080a31b4a053c12640b1811e014c7c3840b1f45023e04783fd038a0202047c059059202c47cf8153011e05a4015408f80a63e1c02c82c901623e7c0a98fa9082a10847d18f910c82023c84080d6811f01647d484210592190420a8f911f46014c7c380b11f3e023c06bc7a728424092047c05905920a6478682a71f56014c7c382971f3e054c01b873101fa035c06f9015011e3e5a061c4771f2d02c603c8fa90bd602c402c82c9084219040db80c30202014c21e8515215a13549ae93130ac62112080c43d215a238a061c0b100b20b2420a8f911f46014c7c38037076e0f448128da51f1a1e9c0a79136816317ac13880819f46014c7c380590592386c32081b7081a049a029c053010209b47d4408180a6369402c82c9090211d47d581011f2d014e02c82c91b4a053c017807902d202040188fa906a6184c70d8413036e3e8c3208f911292215442b88c70aea014c04e8f9708f63eac355868712a1027603280df202e493a040c08106e23ea2040cda500b205a4164814f071200ac0408e1b08223e8a040c059059236940a7809d005501666d2805909063e7c0aa8fa305663ea4763848708fa3eac355865f1f2e1a1c14d89c501623c3202cc2b31f52016413a8f911b4a3b1c0228079004a386c7c381ab03ea3e7c04083d10a6a109c18c40819f0e01941b78da5008a080c0168f8d108a22fc3ce9039207e1bbc384949b08ba0c5202ccda505663ea4763804500f2009470d802d197a0f5c02c80c1018602047c3836b0a92103c0fa8f9f061622fc1bb879d028a052c81c82671f1a0b7c96c85c12292429c11e829484cf0f4421685630a2642b41338ac3057a37c2185c081076e2114216856305663ea403c80251c363e1c41787a30ff242b46d28ec7008a103c0fa8f9f0a263e8c2a4848508f2134c8528fab1f2e2c247e141f582aa18d2040cec71b4a01e40128e1b005a18f43d98f9f1f1a11f40aa80811f2d01661598fa900f2009470d80591f0e104c31e84870cbe3e8c208892e80b336941598fa91d8e011403c80251c360dec2a4840f03ea0edca0f8845085a158c02c81450a2a42b49ae8912856700c47c385511b4a01e40128e1b005a19348e2903d1f223c347d5840305660c2a18ac4791f2d0c2e95e875a8567152c2a38f8700623ea2080cf39005e037c2f882a7029e0404397882b106e3e8a058c0b1028a0acc0128e1b259236947d18f87283e10348f38ec6849f415401d83fd031a434c786834f1e7107160c88fa880c3386c030809d83220be40e2406180f2386c01282c920ca1e8c3fc81911f52093c7d186870c29003e007806120fe0272127c2a71e7107ae09583151d25055e0f5831b02ad07ae1ae80b1124e021c8a8914d156202b45bc835703d6026404941eb8162249c043835d03d6093c0e1830a849f02c4127892686170e049068b8c849f10f41278b6e859f01e4493425ba6ba2e2a0c1c07901320994134409984ce4f1404c820b041223041678db48133099c09c80b7013200a668882b30051026613380b70b9604e410481831a220d44787951f00524bac15a809904b50b7610582b32a91096e133835b064a0c2c12d89ab04ca2e2c5c78267110a29fc16e859d0592053c1b98b7b1dee4bac6d343739692218c494435b84ce04e4192835187323442192c26701264f14167820b11810b3e13380b7059e0744105952a859f099c1d8801702723c3c86a806f016e4f141328325059e0acc10582af062616e42b294590ac610f45b886132a9637aa192c20b286d0c2e87c82b30dd1) (ReplayFast.packedGroup 6 0xf4405e8269237a044c09a81a5039e075c86d836723460eca09acadb003217ac9618bd6817b011c1e88adb0032005c948920f0bd6096405e92c314d20a4c975864b05a64f8c595934f08e102f656d801925224b242a880bd014215ec46085cf277a4952050c13504b22b6c00c9291241e154412b910503b202840c381a4826b1b043618b2b04ae0ecc0ec869f21b102f62a885eb0b0202f49c6405f821604d402f40bd84a60bcc175813b0d362f5a02fc5eb04d22b6c00c9291241e154402385150a261934059805f0002160405e825305e604ea059c0470a2a17ac03a93e30165017e94892c9241e011c2f5861f050a017c19e913505b104d60858adb002e4a449078259237a000401e811395b6096416f8551008e17ac02f836306ca0e040b182ed23da044a077cadb0aa2011c2f590ad0dda080412c805f07020b7c17691ed059603bc089c28903c5042e2f580ff0aa200c40a38415022642b400f810b251e2b6c9f1947500324e2c1994113808e14549ae80ff008e13542f581470062483c2a8804715b64a4400a81a3022604d40ce891f2a360bd404183af2aa1044e2f58075022606da09ac001008e187c2618285075e0bfc29c8134834717ac00d938c8217011c2f5810b2159067683584cd158904d62f583150b1e247c000837e82171a84269917e81ff134402340fd8faa074c8ed4047a5924a44249933d034e0eb435081a3026a17ac96481b9008e0c2408590fd01fa214a023c3ad0346067411b903d0d4217ac2c782c903fa0ed407f894912ba099c02386d9083506e61d6869b0a9a17ac93b90430372145a1d6c5eb075a51c21dad2c9283d0eb62a685eb25ce360437285fb26ba06e60e98372826b04d493f81a703722f4c1d68135834e06e44fd807525260ed430081350c26227a1dac6df03724cf42f5851703a2074c169946504e506e62a8908f037218049649291091d0ece2f593e30c110ec62f59042859717ac9f142898bd64b9c62381d7059615f41b2881a830f0cf41a282890cee16ac2d494650d3e061c29e43ad9f7604d620e8415087a04d4a9c42ad855a049c5438085049d0dc65b88a7f011207d211ac37114fd08be11a822e80a7162c02943a7a27e1dfc1ea414193f2050203cc4c30925003e03c800e874b01e48ae436380f20d8a181c07906050ab603c82ac80bb01e402e42d180f20b4206ac07901a907ce03c81f284e701e4139439980f222321cbc0791135039603c80e4870701e441f414980f205221c0c0790ed108de03c823686ff01e4479437380f2388a1b8c07927610d7603c931e86b701e481b434f80f22382192c079257d0c6e03c9054863301e498e431780f2512218ac07925d90c2e03c85fc85eb01e4a1742e980f2244a16fc07928190b3e03c939284d301e413442bd80f2235a159c079121d0ac603c8902853b01e4465429b80f223b214cc07911910a5603c88f884ef01e448b427580f224c2138c07911a909be03c88da84db01e4495426780f2234212dc0791269093e03c892e849b01e448441ff80f2242a0fac0791251078603c88fe83bb01e448341c580f2237a0d7c07911b1064603c893a82eb01e4463416d80f223a20acc0791271055e03c88ce82a701e448e414780f2115a09bc079123504c603c893681c3084c0ac86a8819f084c005409f8692027a048ce850822509a012c99f16ba076c5b0400b8016366401280311b4d00960058d99004a351c01b80790b1e15046d184110122104c6ce8575019e120c0988da90d56197c0708687127602142d3880b08fa40fc9278d9e8263002c6cc8487019d03860058d99019e120c6d1858f004a36a4355865f0d0e05b2067c00b1b3202442098d9d1b46163c0128d47059206dc87b92c9052e1ca46cf80cf1b521aac23a93310d0e28fa067c0251a8e002c6cc8091082636746d182c925920a5c394847b1b3d02460128d471b4610442c7800b1b3205d424184871b521aac343865f1741002e0128d47019e002c16480911b45002e06780251a8e40f46d4800b1b4e20bc3d187a10ff241dc6d188b725f5002e6c2903d1b5215448e28d7d0262367c070800b0f39033e6c280251a8e033c6b8823d1b4e15443268d9d026e367c0a382c9238a40f46be8da9026304c46b44147804a351c01b917d01be1e743e88da2826f00946a380cf1ae208f46d3864d1b3a100c6c280370a8a03843ce87a3207e1fe462984e300160b2409b90f7069e35f415a82b0826f0b241bd80371b5243cca678d7d0bde03dc199400b8aa200dc23f91c51b5235f40058d6881c300946a3864d1b3a100c01a80370a8a41f2067c0251a8e00d401b837b1ad206ac2ad80cf1b4e103c97c8da101c204f418b8136827b0f4403c853521aa162c962851504a2479427687be826f00946a38427085a051a070c0370ab600946a3803506f60382067c0371ad2156c1bd81ab004a351c01a954b07fa033c070c84504dd033e01b80251a8e00d46b4855b06f606acaa583fd25f236842a892e70d0a0f4407080fd1b5209dc06740fd902e078445640e18aa2361414b8adb23160054164934b054e0a746d440a38b3a0402012c15700f2009409e80e10146184c5e1911101f9038617c8d9d080a368a051cd99027a00dc2a08d8500f200941648153026e028c0c680e11b522e7c33182e881c301e401282c90076)) (q (ReplayFast.packedGroup 6 0xe9210bc26504c10856132838481f3099407c40cd84ca0332079c26501e5072613281c88407099417241ff84ca42620fec26505a107ce13281f28373099413941ab84ca21b2072c26501c9067e1328382829309940a4419984ca2c820c9c265238d063e1329390831b0994134417384ca0af20b1c26513e905661328b3e829709945d7414784ca26e209ec265138104de13281fe826709944bf412f84ca2d92094c265129904161328abc820709940ac40f784ca2bfa077c265176d038e132899c81bf099451e40dd84ca051a067c265173d02c613289c2814f09945dc40a195364b940c8409d82660b32012c02502a502467ec8dc480d702140644069882e44d2032c345019d018e19590ac80b307b45128b35010a0d240b880cb006704ac0948b8328e62c52018c0a1068100b693f841d0366197c99e927f0bd610f42a892bb03720004134933d0126060c0d188532816095a007c43d12a900360078d87001a00c46ca400d801e361c0198d45083e06b40068d8d08f636446cb865f0d0e00b46c58405174200d603a8ca8805b00cc17c8d44801b00cc6a2800f1b0e107c18b8d6f0aee155c0358d8906da364c2a0802d035a010c00180df001a365ca438d9100161a3411d810500b100ce03f8032801b17c42ac83bf092e01a43e587cf0f5600342934033801e361c6c980331acd00b60078d870a1235146c9802d1acd003e6c880631b2e003c6ca809124fe10846a294dd0f4e1c6420a8d8b00ca00d41fe854b00be35bc00092fd06d21792048c0631b2e36440078d9506f61a140488d45034253743d187e90a164dec0cc8003251e002a048c00f1b2a01d4aa040639b22018c007814b1b29018e6c985451a8a332c3d187e90f4e1c641bd81a1001e365481e800326f60654342805f1ade000443f400f86f6003a02cc2f91b15003e6b38d930ab6080c6c3854906d60164284803b2a8a0be46c584010aea0e1c3ce87a720661d3439885ef00c6365c2f985f11af6363407b800f00160abc91f94730521003e20083870f4e1cc43ce903f00061a24154876d001e010ca4d84e3096d018e28480030076521c95990d300160a5c6bd80dd0d9e040c6b7818d260101666c38d931a8a20bc3cf902b00b247e46c440599b0e3514417879d207e364c6b38035035601642c794410ab6018c09e92f90085018e213842d240a362a02cc0911b0e35146b7823d0aee01646c980630a92163ca20882f11d641bc05383a10f3a1e842ec8193031e06548199077044653dc055866b20b9024602c8d9700cf40f400140599ace35146b780630aee08f46c380350a920dac2c7944100b2088c112824b05c2019c077906515f6002c053879d0d0a063410a8343055e35ea033cd6f1b0e351497b8063047a00d42a4858f288220bc05387a102e2095439f83a080b3152492e875e8067351401680030ab6080c2a08d9100b2104c6c580331b2e11ec6c692cb0e5100ce6c88195082200cc2c795350da211a40b1832d001636346bd827b1add01666a280031b2206542088221042e049c03a8260805b156c1018d91090e11f46cb8d8d08d217c46c588b508260adc6b74027805a016424084830c7a11d400180270da2418c7ab40598086016402d805900860f2c0338487000606dc14281692655019e24381690739016e2c784110122121c3d9847b0006016c7a74059808600b42c786ab0bf208fc16b402d9bfe3cdc208858f1d66156c01680590442121c35585f9174101661018f3708263cc423e84871e6611a479e402d9d66080c2778dff1e6e1044005802d000606dc142812708263cc41b78575013a3ccc23a800b008605a40fe8058809b2d5402680b116861144134404d81c62d3c0588b4309b62f4c583812f06960a8c372813704ba2d4c5378443169a013405685bd005607b40338b5722e2445c0934067826e01d43148473024e019c5a840b1912e04dc05880e3169e00ac0ed8b4d088e2d4c25d805716ae29bc93f859d09a6372a071d4730506038c0588b5481c72d540b7812716a205cc27d8645026e067c55580ab160e4f7c121953101c6225c015419f833e1b945aa419fa7322d5443e813701622d5c093825d16a6067c5374283a5de2d52121c28304862b72141c29313d60ac41418ad9051202b42de917114910a4e977849c85132b5424e844315a202c40498add05062b6426992ef087a27ac56985010b361d4a141c2b11fca25e42288ad1088e2b540ed8ad7086e1272140c0ad14b5090e058849c823f047c19f941e804322646ad8d4b024e0654010401b8bd6006a061c1f10185073e2f5867a829717ac0a541b98bd64f5a0d2c5eb102d068e2f58c46833b0a5c0234187864616620c0c1ed1141058e15082f682770a04aa441358c222792020c30f0081044e16d853e821750dc78f40ef847e0b8a04ac269012a0dca05ec5eb071d02ce2f585510412228c1b940a18bd6311c9c6855104120a0c2d781812a3d024e93f843d0031017e2f5938c8033017c00c810a8107546c3ac929880334b2490785eb003203fc05080ef1a96024c1344019808e17ac00c84d1028d006694892c9241e011c2f580bd01de144c05982690126006405080211ab6065426a80828143158c966401995b6006400a804709be2bcc12181a301421be2049c0470a2a4d7404940bd95b6005c2a880470bd6) (ReplayFast.packedGroup 6 0x4cf400786230c66173403a8ca90c5218dc906869700120cf4448822b158a556c3b58439056e11fc23d80030342006a00ec00f0c6600743508953215a07cc0c6401d80ea003c314920d003a0fc412c8021024e2a1c18582ad019e2adc59b9163049d00861f8800f00ea130c2408ca90c5220c41838ca9055a352c0a4401d801e188c31980dd0b9a007417f84770986120425c8075195218a431b920d067a06348f280bb004220c44788256804308dc093802b14ce01341ac879300ee2e6a00ed20d001e01d431b8485090232a431486df215a03840698e190037029424e400f8036007426880dd0986145436f800f0d4619cc99c90f5112a1aac03a920d0042096403c8ef30c0e1ab401182bf09ca021a010c0750dbe483400d800f003a145426984d10986026c654889501ba1a8c33886770ce64ce487a86ab0462063419b8001015e184c418812700560c2c0548491010e42443cd91b1086a2a941678b170042021459780f48153049c654918b2192039c29480e9154a0b3c0c787b7154e53d4596409b912a037435186710ce61aac543809b031a0cdc05480afa1420fe41478613092102a665486131061026e3518673267243d46548259017601e47798831057e10e203cc0f1033e34841fc401d8dbe003c3518671112a007407690b1079a0e2c843401d8036037430986df00ea003c99e936b267243d444a820b003a4ae2007c09b00f203140c6801b034e003a04dc079018a063400d84d1001f03740078ef680f3006c02384c309a6011c5e18019088614ec1d886df039e19349488767212211849b2401d8a2e089c0e884b48037483436f8075003e0154225843d003a01e47d884d30986008c1ae801b161d01e600e843d0896015400f920d00ea026c1c6808700f209fc210801b8b5216ac00d8019060600040c6818302760e646a5409b80ea026c90684e48137007436f86ab0b560cea00ec43d0896015400f920d0dbe007435586a727a6006433b856312ee048c088801b04410076225843d00aa483403a809b003a008c1d784e500f1026e21e844b00aa1b7c03a809b0912124c054846d094e53bc58785ab0d3220ea054c6d30352058204dc43d08961b7c03a851509861b4c3a383af0cee062a043c6df08e64ce42488603066501ee1b080ce80ef04ac399815b01f61272035c153025e01ac594834900ee2d5409f80af142a07a4043820516ce1b7c03d816f241a36dc5b0899f076204ac06580a9037101ee0578a1500d612cc1218b29025e054c03b8b55040a2d9c04381e9027e0d240b7920d16c2267c09580fb03361cf439c8733013602b45ae84431692015c03d40af80d602bc0b8c07502fe07dc19f81b50a1253b2057c869133e05bc5b0812b02a607b4097807700ea02bc5b3817f03ee04fc5aa806b16520d2409086b929da01fc410927f155a0a040658b5d0152110c2e88b4900ae12ec6e582570a2645d445287e0827f04bc03b806b165205c450a8075015e06ec0e18b5514e601d45b3815301120c4412380c880ef01dc4cf843d16ba04fc0a9844b03b62d2203bd0a50d7e0fb403b413f82de2d82035c153025e1a040c4813f087a2d7427b80ad07ae447c3e3872502ee01d450a8a7303d201aa0bbc12f027e10f45ae815303121a0427b83d7223e1f0440c85bd02ee2d9a09fc13f03124464326812f02a62d5403a8a15010e32a4539859f0312446482b888108e6391c004847b292a38ac8298c57088638cc5a4413f96aa1a040a9812f16ce02bc539927f0112088c89d813f0325088e539812f16ce1b540a98a1504d6140408d881f1072413c9a04193825e054c340886903ee4074963899f03da0a045ae816f08f2110c5b091ad1c8105de9a08a72829b3efc5b3411581be021408140d181820214068402d834e00b2068c9510b3a04a2060c26f0b3a05ca051c0a3006700cc4d68897171d027e00a801d1abd0166124818c806705140198059013e42b4194944b01a22e3a04fc059006605145a58b8f1a9a0b6c1cd8ae680b300cc0a2805916962e3c6a682db0c8e4f7c5734059813e42b41a1825900b22ad204fd2ef171d00ce11284b9267a027c5a5826d02022a040198a2525ba02146698dff16fa10f465440339502027c1368101169621ac3ca87fd0db2089425c81ed006605345be80ad23aa04542c7823f018205da0a6ca8104da04045a5886b0f2e1c8c112843d16e649fc0c980891c1e031c0a885090005027e04f826d02022d2c43587970e46089425c81ed05fe2a040a6832f006605dc0568b7d087a2dcc93f81930112383c063953f051905de59a8a8104da0404435878f0db20d1c04d81771712445c35f913b229a435403f8000829b28941368101169621ac3cb8741044a07b45408085029a070c111816582a200320a6c1010db23ee4136409f813e0d1411284b923be2e3a04fc26d03da0894006814502a2053404f800316960594049826d02020304512813516fa08f46ff93191e9108f613680870479030679d81f721ae0404125826c813f024c1368101169621ac3cb8b350ef6027c512833f1e760304125c07f19a62df421e8192818309b4080886b0f1e0d1c6ff8ae501822e240bb809a847b10f45b9405984da02ac8568a8106520cd402c4225971e134c0214223944a16d40cd409f8e8205c41a6809e812b099404a422184ca))) (q (q (ReplayFast.packedGroup 6 0xcd400e86ed06f221a4019803900e2078402b800d030e2a940449473156e2aec21e81db157101c6862827700ae07b483d403382020024019807129161bb403b8379166609648628ab280ef01c4a4581f5001200cc0518101144608d402a81e92106098c5b84071801200cc03885b5063a4bbc5a440718012028c0168071001600dc76480350a8615147d68f8909021e1a038c101001200cc36a80a300e207d45a480c310c644ac03b8b7a80e301c415d86f280f300b475d80351eed01de21e837080e300249778344806b0634124855b2619004681e87070e2240844049267243a0b041619153002100c6157801c805b0024049858f006a00b40c6948b0dda42b41948103020a523417f8159043a02ac08a80df048a01043b0402d84b200b403b8030805b002404981a3059600b201ac0090126068c165803500e200b6182802d034a15343108655257603f2016c00909a600b2038c0350012024c03881c700ef00240fb80930596017c0d9810d016501c601a8071006300c403b954102f600249ba81a301260b2c2a8809503f2026400040778012017a018c0090062024a038c259006b0024049927f0b1e0634a4590ad066a0ca421e89d300d21b549a08819211a00d413a81e1289e09da01ac9d3234a45b4505803513c501a655f8a3f16822a9c0c840678896008a031c2e906aa0664841814c80bb10ec1aa400fa48e003a015c00924fd008e011802a80b71b542ce9084809b142402640519d120a9c7e8404da15a01341958051035a42b4194804d06560d74654803b041e14b4034833280a332a420f8492809b521c85640478f160072022c04501c6522c09e4045803e008c015843d028e02b400480b101f21b5c7dc812925de04f2011c023027a008c07c80090162168400f80892916063407980e3045a0c743cb87910e461d8c486824506ea051a011c01f00460114023804d00a2251c02a80091341015636a8501064e046c40f8839225d014602283fd004632a400f812d0012522c93f90031c8d01364ad948b12c9011e0228023003e04b41ab86d900120a2c02381f12255011e30f8a5312cd01162cd859f0012259a01ad1f30aba42a2011c045003e008c01a80390b3e022436a92ef133e07c4a82403984b20ce4195948b00e100d6011803504b21b9c01c868500c601c201ac0230b3e007c04483fd031a00d400e80450d0a0c8c93f8e1d06b64bbc4cf81f122b626fca7681712456043a01ac035008b4bbc01cc009138900d6011859f003e4bbc4cf81f1063a456c06b89be80474bbc4b24021a876007200fc02102e6008c21e82710b7a007c0ba8299001209bc19380c102ae08dca2e402385320024060826f003e05d40158ca924fe022c1194021a91606ba00fd2ef035d007600f801d0485007e00f84d1008e00841ab844b0071008624e801f09b6477a00fc49d25de007c01186d9004201140288057006a51ec4f88815149d00d60288145008a013400f849d0042008c1ab831f13e2210c0ed82d5279200d2028c49d0dca4294022801f00460084004897d042251ea022c43d008901360228009009a10f457a404d8042008c24e801f008a002444b8983009a015c36c81f106ae02b4a3d81db0e8605ac57c839527ba077a026c021001210f40ae8af503b62be2022c00901260d5c14980398012084c1a281ab00ba32a470e401f893a0084011800915ce00e456f8a53003d00e601c843d15c100e60048ae70046008401c866d149500e6022897b1112222c0048ae70046008401c8873149500e605685bd0db207c41a387970f1e1e5439187c50ffa412421591d500a215642cb8591223615bc33387ff007240e431d83a2808b225c24e403580422bc42ef89f28047127444b800901ee1b5c08080210266015c9778163102a03e2010c49d2916090c01081ef026e0024159802303ba166c14981c5069e097a011c293093a522c121802103de00241a7813705661b541af87950ffa04dc00482b3087a09342de93410535008624e88970539007e97789ec803b522c24e401b813e042200bd26d008a4c3a007c3fd19523862004d20d001e18dc314801709a2470400d8ac5003a0024448401da41a005c8e0800f0c6e18a400d8ac52206074407f81be8037005c88181e5238203b4221844b001e18a431b860f241a01d4342801b024e0134015807b0f261de400e811315d1007609580cf049e04d45ca401b801e005c31b80ff09a2010c006801b090e0f3423d80030396007402d82391c0d007600b844b0069006e00b844b00ea32a40d04019878e3d1a00bc00f0c66188c31b86df00ea005c00f843d031a00644c0801b0a2a130c23b801d0096050434b800905fa076412b401d801e18dc21e8019003e06344c080550c66483436f807504a2007434b833d27f608ac8f281e31c4223c4212832506ba050a00ec00f0c6e10f400c80550039006e0078637087a006400f818d1302015490686df00ea439c0e881d304ae006c00ec0b9231e19cc39b401b8c6618a431b868505fe1a5c19e822b2946556c3f18ac50ed60b1c0218f3f16f64e8c4c380e500ce0404a9680fb026a099a00bc01d267a063400786230c6603742e68637008e1b7c28b81d304ae074403a8ca90c52483400d80b92342463c0a088b905a608bc1d583a9158a005c1478773053d006e36f851703a6) (ReplayFast.packedGroup 6 0x61298039005a003c2ab92c911824fcc000800f0aae230496493c304a6172c09d85d1000a500c026400f84a6174436486c30d9a00e4002802d005e196c99c804b009e014c17d85e9001e3b9c01b800b15fa3ab2029c1d705a60aac026404f84a6174436486cd26fe19840c290e526ae013611b839700c5012e1298039000100be12985cb0b9e00e400283b7005a40f42aa810b11821804017861d13f2189443a90e5158a0002017c5ff207a00b402590bf0bd2386401794f880970aec1a2402f805a3b9c01b800b05922bf42a280eb029e3b146f181951099004e009803700160b24017814f054e005c7654039807201062688004807314240028169007200ee00680430006054403340398a12001401c92c900764ccc12c8169005a107c0258ca8807700e49648557000a4f14460806f063100e601d804121a61554959804d007201b404e93c5062501369599333000900e600283d5072a0964284816900fe06641748039063608dc77b918506a900e61748199005a01d401c814d1d1a1b54011908500b9012e01180391d1901261578032808314242494019801a00640214039833201d42ce814c806704e41a880b72a9100962f4888510c900160028033004a1f343794033800a009401994870de500ce0208005004a00cc01c865f10ee40f415d811f011e0d12020d48b00490016012948b000a00e62698024800b00140128033043e00b4358941f047e0734a2d4005804a0014aae865e800b06b40c68025000a00cc01c80410996012a020c033004a00140d680390a120c6c18b80050a2a10f43728437043100e617c818d005a21146ba86ad047603740928049063500960048039009e00949df81668073010401c818d049200cc016804d001653fc01b82170792150475f855b24da40843ff856b0b3a016c21e8bb0809b00e4027804d004a19840b3404f809a010401280390066013c0b4811d068a4efca0f404f804a057ca4e404d90d20092020c02500720bfc004811704d5009601c803300820024012804700ae054c18e8190808f267c18e89c4804b009401b802d004a00cc02081fd001201a401c83cb078653fc7d080711f1e10f415f4041809a00e4012800b005a01d40208046809b0134027843d042d013e0068025001600e4135804d005a013c0db903d1ba60a94028c1210039013e0c68ef7087a0c5a026c0dd004a002c01c800904d607dc006804d1a72002c1358049812e1424a75935f239602fc0bc804e804b002402480550072063402982ff049200cc01680511b7e35b494087570e0203740398025040601ac11b807700fe44aa03bc3fd005a354c08a8d751ba2517420980910b7616f4924406b83ee00b46df806b1aea374420983bf1b963fc41c8839f036101ce0168dbf1ba20efc2618dca80d700b420f8d7480a3014402d8103025e0754053405b8b3a2d9ca3d819080a3052c2ce8bb0809301540298039031a09242138051092a012421e800903fd01260168dbf1ada01242af8d2480a300e40c68ef700a645d4115821b0ba202ec21c807300aa0bfc019807b00d60fa402d80230012096c06a81ef00ee014203dcef70ba202ec478843880b700e40c68ef700a645d4115821b0ba201cc05d805505fe00cc0f8805b008a03bc25d812b03d622cc00e8199058a0cc4028405b83e200e40c68ef700a645d4115821b0ba201cc05d805505fe00cc89887970e46031c044805b001210f40288b9b032e01de19781eb0039015601c82ff006607f403880770072063401982ff00a607f40388ef722ea0bbc2e880730c0e015405d8439005a054c00f80d503de00244788069016a35cc27a847524d101c603d8153003e09d40f785bd00e2517203dc057133e51ec4dd40558072063402985d101763bdc02a843880ef015c02dc43d004501560b788f080a700cc029800d03fa015402d8071801201a202dc02d271e0d4c0004055807206340298055001a07f41248033005a016c00480691eee4e3c7818ebb0ace49b496487cd0eaa0a5c9198f7a80d3167410a80570321016e15782eb14d1014e01c818d00a60156a39804b1dd20abc0de8075255d014e1ca82ff007200cc17480530732022403a8b1b087a0132029c2e90332063402980c700ae267c36c81f128f60d7c1aa87911dee1d8c22d405385d206640c6871b0e3a1f043b1933f04820dd41aa4051887a10e415683f9042e01ac1228765019901361ca856303320534174805b06a901064e78321142900e612c803300720134082811501be040c0f480ab215a0bfc8c1871b008205649c2801d00a64e5c022404d806600e4034859d272e0134028897313c6079c02a8085156e420c21e8ab880a7021402b80fb13aa070c03b40518b7e20f4055881f22e21c8c362894e809b4e5c019803900d2167410086ed005a078400f816d00e220f49c2804d103e00743a080fb060204c4340818902de13d43f0933d00a611dc23c847500023a3c0284069801228fc05380a100d2002455f819101564e1400e90ad05fe01dc9cb89c480ef07a4064871d0e7603ec0cd81c1050e060201cc6ed001200cc434837900ee00e44e28abf03222d0410e805703da0b9a03bc6ed06f221a40818045020a07f40ac81ed043a01dc868814a80ef1bb41bc8159020a087443481fd04020024016843d0ada085c6bc4039a15a)) (q (ReplayFast.packedGroup 5 0xab2000c00f003a016426881a70012007c01c80210001003e00e84d1034e015400f800f003600ee81e803a803713440d380090bf22a6a007c01d00b20154891805d0036003c027804900be014c1e69168804b13441db8003008e009202fc06d00e6027202ac083003b001400e805514fe00148918045808a003202ac049009e002400e800500b20174031807500e2017c00785631dd2015486a843d0c262a1c18b8830801f01240318067009e017403a8ce300fe01bc0078072808b01144b2404b9f12018470940279d923afc06d8de2804b003401b80251bfe009c79d40018002012a01cc03900950076186801c81074ccc00e401b8096006c00e4065852e0192040d3e9003901fe040801c80f70a5c1034077852e072203ac8c1009501ce189804a80e33c3c025406f816e012a035c297280101a614b951a80cf228c02540638272007202ed3c50039016e14b8a4480ab09f400e4053856a0072027c20b00390126104801c807f385c7c180db1f41009600680371e76538c79784ef004900ce6ff80371e76036c797401f8012134400f829725920f54019865f25c6005468e83dc8067007c14b92c907aa0d148b9833f02fa063422581f70efe012401f928d006614a412882290d5e0e9a024c02300063a340ff808280670d1401f928d0a5a445c35f86c3011a481a00fc4d1003a0aec15c8493003a0ae40b482bb0cbe0634157820b0066082417f801f009d000e0248002803f01fc01c9123001a010c0018151004610ec00f404f803a0ae41c4804f055a1ae41e6839e808b015c14a4019801a0f2c00c401f803e01144b0895a805300a44ae404f9ac205a4011404d84b2012e02594390319012e0c6948b000a290a024c165008500b619a801c8053055414640258a820dda00bc43d0605002e52c895a800f00b401b800b000e3872009ce0d1bc238442a18034801f50dc2b24007805a4c12000c00f000e004c02480070026006c00293cd001e00040128037002e0b2200dc13905ba02dc0144017801600e400283b7049200b4083814f002e006c7644013800a001c9e6800f00020edc124801d068a462c1c98012800f003c0008005000e4b241078ac5002a136c017c3dd0dca133c321913e800f003c0008039000a0edc016800705760abc84a8397033205342ce8de6800f0824007800100720014003909509b6237486988330bd2002c6378066803703446f14007805a0e5c0cc814d004a167470e4001800200e4002911121c613740fd903d251a462c00d82f10bd2001c22582ac801f00141db82490a521554106820b0aae425400e83450026003c50b8ac4801f229c949828f0139) (ReplayFast.packedGroup 4 0x250e40028001267a0004001948b0529000e2688001009a13540018001291625940038001291629fc02b800c800f000405580f92916001c53f88830d8a1c8c40f8fdb150e51cc00b400780024cf402084d509a2000485680310dda0124027948b0012001c01581a308420b2c05e807d2331001e00090ad005a001ca45829512ca015c53f40078002522c0038613150e32a41be40078002522c261801680070004a45800915350006003800110d2002408c936d000606740b492cb283e142400392cb0002046403280370066009c01f804b00220362003c00301020002001c4d500030164000800f033a4b2c0058015076e007c0018039000e003400980090aaa40f4965806a802713e40098079047e00dc01a8eb2800f01dc00d859d0646001a001c001033a01a400186ab264240f401e4003800201a49658015033a110c225802300064b54284852b00322b941f9900d150d0066034819d0232538c5434015800a01a4021801914fd002e00092cb001e197c81e85552636005401780050016010c00680190051002e0028bd30015006e004807b16cd003e26884d30002010453f80690089002e005805b04f10006000800f003a016426881a700aa007c01d803909a200340d38009076e0094009844b00a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29681 : (runProg 6 (evenMask 217) (s29681,get4 s29681 0) p29681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h48 h60 h82 h84 h86 h88 h104 h106 h110 h112
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s29681 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R (R Z7850 u110 110) u116 116),(R u1 Z3 1)⟩,⟨(R u112 (R u79 Z794 79) 112),(R Z5125 u60 60),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1930,Z6062,Z1930,Z1930⟩,⟨(R u113 Z2947 113),(R Z6972 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z249,(R (R Z4308 u60 60) u86 86),Z249,Z249⟩,⟨Z1265,(R Z5381 u86 86),Z1265,Z1265⟩,⟨(R u106 Z2176 106),Z6411,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 Z3166 127),Z7126,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4813,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1501,(R Z5586 u60 60),Z1501,Z1501⟩,⟨Z2368,Z6622,Z2368,Z2368⟩,⟨Z3326,(R (R Z7575 u92 92) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z656 79),(R Z4977 u60 60),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1734 u42 42),Z5776,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2733 113),(R (R Z6814 u68 68) u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3581,Z7691,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3832,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1027,Z5154,Z1027,Z1027⟩,⟨(R u104 Z1966 104),(R Z6106 u83 83),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2995,Z6992,Z2995,Z2995⟩⟩,⟨⟨(R Z296 u86 86),Z4560,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1298,Z5431,Z1298,Z1298⟩,⟨Z2218,(R (R Z6479 u92 92) u110 110),Z2218,Z2218⟩,⟨Z3221,(R (R Z7167 u110 110) u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u106 Z504 106),Z4859,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1517,(R Z5650 u60 60),Z1517,Z1517⟩,⟨(R u49 Z2518 49),Z6682,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,Z7622,Z3395,Z3395⟩⟩,⟨⟨Z697,Z5011,Z697,Z697⟩,⟨Z1788,(R Z5816 u60 60),Z1788,Z1788⟩,⟨Z2773,(R Z6834 u68 68),Z2773,Z2773⟩,⟨Z3635,Z7725,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3886,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5314 u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u104 Z2060 104),(R Z6155 u110 110),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u127 Z3045 127),Z7029,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z354,(R Z4704 u60 60),Z354,Z354⟩,⟨Z1341,Z5510,Z1341,Z1341⟩,⟨(R (R (R Z2268 u42 42) u48 48) u60 60),(R Z6523 u116 116),(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R (R Z2268 u42 42) u48 48) u60 60)⟩,⟨(R u127 Z3249 127),(R Z7347 u83 83),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4907,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1550 u86 86),(R Z5707 u60 60),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2542 49),(R Z6716 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,(R Z7644 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z731 15),(R Z5054 u60 60),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1827,(R Z5959 u68 68),Z1827,Z1827⟩,⟨(R u63 Z2826 63),(R (R Z6859 u68 68) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3680,(R Z7759 u110 110),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z194,Z4088,Z194,Z194⟩,⟨(R u88 Z1218 88),(R Z5351 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2102,(R Z6290 u83 83),Z2102,Z2102⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7108 u92 92),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z423 1),Z4757,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1447,Z5543,Z1447,Z1447⟩,⟨Z2288,Z6563,Z2288,Z2288⟩,⟨(R u127 Z3294 127),(R (R Z7431 u92 92) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z604,(R Z4944 u86 86),Z604,Z604⟩,⟨(R Z1631 u24 24),(R Z5741 u60 60),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2632 113),(R (R Z6745 u68 68) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3527,(R Z7673 u92 92),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z754 79),Z5093,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1893,(R Z6011 u68 68),Z1893,Z1893⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6920 u83 83) u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3730,Z7789,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 (R u82 Z904 82) 84),Z5129,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1934,Z6078,Z1934,Z1934⟩,⟨(R u113 Z2956 113),(R Z6977 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z263,Z4381,Z263,Z263⟩,⟨Z1274,(R Z5389 u86 86),Z1274,Z1274⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6438 u116 116),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3195,Z7135,Z3195,Z3195⟩⟩,⟨⟨Z488,Z4818,Z488,Z488⟩,⟨Z1505,(R Z5606 u60 60),Z1505,Z1505⟩,⟨(R Z2373 u42 42),Z6655,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3352,Z7582,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z660 79),(R Z4989 u60 60),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 Z1749 106),Z5782,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2744 113),(R (R Z6820 u68 68) u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,Z7695,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3847,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1063,Z5159,Z1063,Z1063⟩,⟨(R Z2001 u40 40),(R Z6121 u92 92),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3003 106),(R Z6998 u116 116),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z300,Z4588,Z300,Z300⟩,⟨Z1307,Z5444,Z1307,Z1307⟩,⟨Z2230,(R Z6490 u92 92),Z2230,Z2230⟩,⟨(R Z3227 u110 110),Z7172,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4866 u60 60),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1527,(R Z5661 u60 60),Z1527,Z1527⟩,⟨(R u113 Z2525 113),(R (R Z6690 u110 110) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3412,(R Z7629 u110 110),Z3412,Z3412⟩⟩,⟨⟨Z708,Z5018,Z708,Z708⟩,⟨Z1808,Z5829,Z1808,Z1808⟩,⟨Z2787,(R Z6838 u68 68),Z2787,Z2787⟩,⟨Z3642,(R Z7730 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4012,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1129,(R Z5329 u86 86),Z1129,Z1129⟩,⟨(R u112 (R u104 Z2065 104) 112),Z6163,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u127 Z3056 127),(R Z7034 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4735 u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1364,Z5521,Z1364,Z1364⟩,⟨(R u112 Z2273 112),Z6531,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u127 Z3254 127),(R Z7351 u83 83),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z568,Z4911,Z568,Z568⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5715 u60 60),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6721 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3464,(R Z7650 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z737 15),(R Z5074 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1834,(R Z5979 u68 68),Z1834,Z1834⟩,⟨(R u127 Z2846 127),(R (R Z6875 u68 68) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3697,(R Z7764 u110 110),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4116 u60 60),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5361 u60 60) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2108 u42 42),Z6315,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3127 63),(R Z7113 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4766 u60 60),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1471,Z5553,Z1471,Z1471⟩,⟨Z2304,Z6579,Z2304,Z2304⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7439,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z4953,(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨Z1659,Z5753,Z1659,Z1659⟩,⟨(R Z2668 u60 60),(R (R Z6768 u68 68) u83 83),(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3538,(R (R Z7678 u92 92) u110 110),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z760 15),Z5103,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1899,(R Z6022 u68 68),Z1899,Z1899⟩,⟨(R u88 Z2900 88),(R Z6934 u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3746,(R Z7805 u116 116),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3814,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z934,Z5139,Z934,Z934⟩,⟨Z1944,(R Z6086 u110 110),Z1944,Z1944⟩,⟨(R (R Z2986 u42 42) u60 60),(R Z6981 u92 92),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨Z270,Z4476,Z270,Z270⟩,⟨(R Z1285 u81 81),(R Z5405 u86 86),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6447,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3200,Z7144,Z3200,Z3200⟩⟩,⟨⟨(R u106 Z495 106),Z4828,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1509,Z5614,Z1509,Z1509⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6666,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3359,Z7587,Z3359,Z3359⟩⟩,⟨⟨Z686,Z4994,Z686,Z686⟩,⟨(R u106 Z1756 106),Z5790,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2755,(R (R (R Z6825 u68 68) u92 92) u110 110),Z2755,Z2755⟩,⟨Z3615,(R Z7709 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5164,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u104 Z2007 104),Z6130,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z3007 106),(R Z7006 u116 116),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4616 u60 60),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1321,Z5470,Z1321,Z1321⟩,⟨(R Z2237 u111 111),Z6502,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u63 Z3234 63),(R Z7331 u83 83),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4881 u60 60),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1533,Z5669,Z1533,Z1533⟩,⟨(R u113 Z2530 113),(R Z6702 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3420,(R Z7635 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R Z719 u110 110),Z5024,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1814,(R Z5837 u60 60),Z1814,Z1814⟩,⟨(R Z2802 u86 86),(R (R Z6845 u68 68) u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3649,Z7736,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z146,Z4032,Z146,Z146⟩,⟨(R u88 Z1158 88),(R Z5337 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z6234 u83 83),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u127 Z3063 127),(R Z7057 u83 83),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4741,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1390 u92 92),Z5532,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6539,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u127 Z3261 127),(R Z7390 u83 83),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z580,Z4920,Z580,Z580⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5720,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z6728 u68 68) u116 116),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3500,(R (R Z7657 u92 92) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z743 79),(R Z5078 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1849 104),(R Z5987 u68 68),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u127 Z2852 127),(R (R Z6881 u68 68) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3704,Z7768,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4155,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1251,(R Z5370 u86 86),Z1251,Z1251⟩,⟨(R u106 Z2115 106),Z6331,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3151 127),(R Z7117 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4788 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1482,Z5560,Z1482,Z1482⟩,⟨(R (R Z2342 u110 110) u111 111),Z6595,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3318,Z7448,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z621 15),Z4957,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5759 u60 60),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2673 u20 20) u60 60),(R Z6782 u68 68),(R (R Z2673 u20 20) u60 60),(R (R Z2673 u20 20) u60 60)⟩,⟨Z3553,(R (R (R Z7682 u92 92) u110 110) u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z766 15),Z5107,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1917,Z6030,Z1917,Z1917⟩,⟨(R u49 Z2920 49),(R Z6943 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3763,(R Z7813 u110 110),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),Z5148,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1956,Z6094,Z1956,Z1956⟩,⟨(R Z2990 u42 42),(R Z6988 u110 110),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z288,Z4532,Z288,Z288⟩,⟨Z1291,(R Z5416 u86 86),Z1291,Z1291⟩,⟨Z2212,(R Z6463 u92 92),Z2212,Z2212⟩,⟨Z3212,Z7162,Z3212,Z3212⟩⟩,⟨⟨Z499,Z4849,Z499,Z499⟩,⟨Z1513,Z5620,Z1513,Z1513⟩,⟨(R u49 Z2509 49),(R Z6674 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3380,Z7604,Z3380,Z3380⟩⟩,⟨⟨Z691,Z5002,Z691,Z691⟩,⟨Z1773,Z5804,Z1773,Z1773⟩,⟨Z2766,(R Z6829 u68 68),Z2766,Z2766⟩,⟨Z3619,Z7721,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1084,Z5178,Z1084,Z1084⟩,⟨(R Z2029 u111 111),Z6146,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3013,(R Z7013 u116 116),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z343 79),(R Z4644 u60 60),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u82 Z1331 82),(R Z5486 u60 60),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2242,(R Z6518 u110 110),Z2242,Z2242⟩,⟨(R u63 Z3241 63),(R (R (R Z7339 u83 83) u92 92) u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4901 u60 60),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1542,Z5679,Z1542,Z1542⟩,⟨(R u113 Z2535 113),Z6710,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,(R (R Z7640 u92 92) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R Z723 u110 110),Z5033,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1820,(R Z5872 u60 60),Z1820,Z1820⟩,⟨Z2806,(R Z6851 u68 68),Z2806,Z2806⟩,⟨Z3665,Z7743,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4052,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5341 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2083,(R Z6255 u83 83),Z2083,Z2083⟩,⟨(R Z3118 u116 116),(R Z7095 u92 92),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4749 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,Z5539,Z1400,Z1400⟩,⟨(R u106 Z2283 106),(R Z6555 u110 110),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R u63 Z3273 63),(R Z7424 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z587,(R Z4940 u86 86),Z587,Z587⟩,⟨(R Z1627 u24 24),Z5726,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2597 49),(R Z6737 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3506,(R Z7662 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z748 79),(R Z5085 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1873,(R Z5995 u68 68),Z1873,Z1873⟩,⟨Z2870,Z6896,Z2870,Z2870⟩,⟨Z3722,Z7774,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4263 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1259,(R Z5374 u86 86),Z1259,Z1259⟩,⟨(R u106 Z2166 106),Z6343,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u127 Z3162 127),Z7122,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,(R (R Z4797 u60 60) u86 86),Z459,Z459⟩,⟨Z1496,Z5576,Z1496,Z1496⟩,⟨(R Z2347 u111 111),Z6611,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3322,(R Z7567 u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z645 79),Z4968,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5765,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6791 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3566,(R (R Z7686 u92 92) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z789 79),Z5114,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1922,Z6051,Z1922,Z1922⟩,⟨Z2935,(R Z6968 u116 116),Z2935,Z2935⟩,⟨Z3771,(R (R Z7843 u110 110) u116 116),Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,(R Z7852 u116 116),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5126,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1931,Z6063,Z1931,Z1931⟩,⟨(R u113 Z2952 113),(R Z6973 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z250,Z4324,Z250,Z250⟩,⟨Z1267,(R Z5382 u86 86),Z1267,Z1267⟩,⟨(R u106 Z2177 106),Z6419,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3175,Z7127,Z3175,Z3175⟩⟩,⟨⟨(R Z484 u42 42),Z4815,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1502,(R Z5596 u60 60),Z1502,Z1502⟩,⟨(R (R Z2369 u42 42) u48 48),Z6623,(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨Z3327,(R Z7576 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z657 79),Z4978,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1735,Z5778,Z1735,Z1735⟩,⟨(R u113 Z2738 113),(R Z6817 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3585,Z7692,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3837,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,(R Z5155 u60 60),Z1046,Z1046⟩,⟨Z1969,(R Z6107 u83 83),Z1969,Z1969⟩,⟨(R u106 Z2997 106),Z6993,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z297 u86 86),Z4572,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1300,Z5432,Z1300,Z1300⟩,⟨Z2223,(R (R Z6482 u92 92) u116 116),Z2223,Z2223⟩,⟨(R Z3224 u110 110),(R Z7168 u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u106 Z505 106),Z4860,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1518,(R Z5652 u60 60),Z1518,Z1518⟩,⟨(R u49 Z2521 49),Z6683,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3397,(R Z7623 u110 110),Z3397,Z3397⟩⟩,⟨⟨Z702,Z5012,Z702,Z702⟩,⟨Z1789,Z5823,Z1789,Z1789⟩,⟨Z2774,(R (R Z6835 u68 68) u110 110),Z2774,Z2774⟩,⟨Z3637,(R (R Z7727 u110 110) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,Z3942,Z88,Z88⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R Z5325 u60 60) u86 86),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z6158 u116 116),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u127 Z3049 127),Z7030,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z364,(R Z4724 u60 60),Z364,Z364⟩,⟨Z1343,Z5511,Z1343,Z1343⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6526,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u127 Z3250 127),(R Z7348 u83 83),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z562,Z4908,Z562,Z562⟩,⟨(R Z1551 u86 86),Z5708,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2543 49),(R Z6718 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,(R Z7647 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z732 15),Z5055,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1828,(R (R Z5966 u68 68) u83 83),Z1828,Z1828⟩,⟨(R u127 Z2834 127),(R (R Z6860 u68 68) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3683,(R Z7760 u116 116),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4092,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5352 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2104 u42 42),(R Z6302 u92 92),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7109 u92 92),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4758,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,Z5548,Z1452,Z1452⟩,⟨Z2295,Z6566,Z2295,Z2295⟩,⟨(R u127 Z3295 127),(R Z7432 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4949 u86 86),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u88 Z1646 88),Z5746,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2634 113),(R Z6746 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3528,(R (R Z7674 u92 92) u110 110),Z3528,Z3528⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5100 u60 60),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1894,(R (R Z6015 u68 68) u110 110),Z1894,Z1894⟩,⟨(R u88 Z2889 88),(R Z6921 u83 83),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3739,(R (R Z7791 u110 110) u116 116),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 (R u82 Z905 82) 84),(R Z5136 u60 60),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1941,Z6079,Z1941,Z1941⟩,⟨(R u113 Z2958 113),(R (R Z6978 u92 92) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z267,Z4383,Z267,Z267⟩,⟨Z1280,(R Z5392 u86 86),Z1280,Z1280⟩,⟨(R (R u106 Z2184 106) u110 110),Z6442,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z3196,Z7136,Z3196,Z3196⟩⟩,⟨⟨(R u106 Z489 106),Z4823,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1506,Z5607,Z1506,Z1506⟩,⟨(R (R Z2374 u42 42) u48 48),(R Z6659 u110 110),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3353,(R Z7584 u110 110),Z3353,Z3353⟩⟩,⟨⟨Z669,Z4991,Z669,Z669⟩,⟨(R u106 Z1752 106),(R Z5786 u60 60),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2745 113),(R (R Z6821 u68 68) u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,Z7696,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3848,Z35,Z35⟩,⟨Z1064,Z5160,Z1064,Z1064⟩,⟨(R Z2002 u40 40),(R Z6122 u92 92),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3004,Z6999,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z308 15),Z4592,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1310 u18 18),Z5455,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2231,(R Z6491 u92 92),Z2231,Z2231⟩,⟨(R Z3228 u110 110),(R (R Z7295 u83 83) u92 92),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u15 Z519 15),Z4867,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1529,Z5662,Z1529,Z1529⟩,⟨(R u113 Z2526 113),(R (R Z6691 u110 110) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3413,(R Z7631 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z711,(R Z5019 u60 60),Z711,Z711⟩,⟨Z1810,(R Z5830 u60 60),Z1810,Z1810⟩,⟨Z2796,(R Z6839 u68 68),Z2796,Z2796⟩,⟨Z3644,(R Z7731 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4016,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1141,(R Z5330 u86 86),Z1141,Z1141⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6165,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u127 Z3057 127),(R Z7035 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4737,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1383,Z5522,Z1383,Z1383⟩,⟨(R u112 Z2274 112),Z6534,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3256 127),(R Z7352 u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z573,Z4912,Z573,Z573⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5716,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6722 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,(R Z7651 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z739 15),(R Z5075 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1838,(R (R Z5982 u68 68) u92 92),Z1838,Z1838⟩,⟨(R u127 Z2847 127),(R Z6876 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3699,(R Z7765 u110 110),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4148,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,(R Z5362 u86 86),Z1235,Z1235⟩,⟨(R u106 Z2110 106),Z6319,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3128 63),(R (R Z7114 u92 92) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4767,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1478,Z5556,Z1478,Z1478⟩,⟨Z2318,Z6583,Z2318,Z2318⟩,⟨(R u127 Z3299 127),(R Z7441 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z4954,(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5755,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2669 u20 20) u60 60),(R (R Z6774 u68 68) u83 83),(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,⟨Z3539,(R (R Z7679 u92 92) u116 116),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z761 15),Z5104,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1905,(R Z6023 u68 68),Z1905,Z1905⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6936,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3747,(R Z7809 u116 116),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3816,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,Z5143,Z936,Z936⟩,⟨(R u104 Z1951 104),(R Z6087 u110 110),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2987 u60 60),Z6982,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z272,Z4516,Z272,Z272⟩,⟨(R Z1286 u81 81),(R (R Z5406 u60 60) u86 86),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6450 u92 92),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z3201,(R Z7148 u110 110),Z3201,Z3201⟩⟩,⟨⟨Z496,(R Z4836 u60 60),Z496,Z496⟩,⟨Z1510,(R Z5615 u60 60),Z1510,Z1510⟩,⟨(R u112 (R u104 Z2497 104) 112),Z6667,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3372,(R Z7593 u110 110),Z3372,Z3372⟩⟩,⟨⟨Z688,Z4996,Z688,Z688⟩,⟨Z1761,Z5791,Z1761,Z1761⟩,⟨Z2756,(R (R (R Z6826 u68 68) u92 92) u116 116),Z2756,Z2756⟩,⟨Z3616,Z7710,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5166,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u104 Z2009 104),Z6131,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u106 Z3008 106),Z7007,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4628,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u82 Z1322 82),(R Z5471 u60 60),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R Z2238 u111 111),Z6503,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u63 Z3235 63),(R (R Z7332 u83 83) u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4889,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1536,(R Z5670 u60 60),Z1536,Z1536⟩,⟨(R u113 Z2531 113),(R Z6703 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,(R Z7637 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R Z720 u110 110),Z5026,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1815,Z5854,Z1815,Z1815⟩,⟨(R Z2803 u86 86),(R Z6846 u68 68),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3651,(R Z7737 u110 110),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z148,(R Z4044 u60 60),Z148,Z148⟩,⟨(R u88 Z1159 88),(R (R Z5338 u60 60) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u112 (R u104 Z2074 104) 112),(R Z6242 u83 83),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨Z3068,(R Z7067 u83 83),Z3068,Z3068⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4742,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5533,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6546,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7411 u92 92),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z581,(R Z4937 u86 86),Z581,Z581⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5722,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6729 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3501,(R Z7658 u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z744 79),(R Z5079 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1855 104),(R Z5990 u68 68),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2855,(R Z6883 u68 68),Z2855,Z2855⟩,⟨Z3706,Z7771,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4160,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,(R (R Z5371 u60 60) u86 86),Z1254,Z1254⟩,⟨Z2135,(R Z6335 u110 110),Z2135,Z2135⟩,⟨(R u127 Z3152 127),Z7118,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4789 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1491,(R Z5564 u60 60),Z1491,Z1491⟩,⟨(R (R Z2343 u110 110) u111 111),Z6599,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3319,(R Z7450 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z622 15),(R Z4964 u60 60),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5760,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,(R Z6783 u68 68),Z2700,Z2700⟩,⟨Z3559,(R (R Z7683 u92 92) u110 110),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z785 79),Z5109,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1918,Z6031,Z1918,Z1918⟩,⟨(R u49 Z2921 49),(R Z6959 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3765,(R Z7816 u116 116),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z5149,Z1023,Z1023⟩,⟨Z1960,Z6095,Z1960,Z1960⟩,⟨(R (R Z2991 u42 42) u60 60),(R Z6989 u116 116),(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨Z291,Z4544,Z291,Z291⟩,⟨Z1292,(R (R Z5417 u60 60) u86 86),Z1292,Z1292⟩,⟨Z2214,(R Z6473 u92 92),Z2214,Z2214⟩,⟨Z3214,(R Z7163 u110 110),Z3214,Z3214⟩⟩,⟨⟨(R u106 Z500 106),Z4850,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1514,(R Z5623 u60 60),Z1514,Z1514⟩,⟨(R u49 Z2510 49),(R Z6675 u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3392,(R Z7608 u110 110),Z3392,Z3392⟩⟩,⟨⟨Z692,Z5003,Z692,Z692⟩,⟨Z1774,(R Z5805 u60 60),Z1774,Z1774⟩,⟨Z2767,(R Z6830 u68 68),Z2767,Z2767⟩,⟨Z3620,Z7722,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3879,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1085,(R Z5181 u60 60),Z1085,Z1085⟩,⟨(R u104 Z2057 104),Z6147,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u63 Z3030 63),Z7014,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4676,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u82 Z1332 82),(R Z5497 u60 60),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2251,(R Z6519 u110 110),Z2251,Z2251⟩,⟨(R u63 Z3244 63),(R (R Z7341 u83 83) u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4903 u60 60),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1545,(R Z5685 u60 60),Z1545,Z1545⟩,⟨(R u113 Z2537 113),Z6711,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R Z7641 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z726 15),(R Z5034 u60 60),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1821,(R Z5954 u68 68),Z1821,Z1821⟩,⟨(R u63 Z2808 63),(R (R Z6852 u68 68) u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3666,(R Z7744 u110 110),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z163,(R Z4059 u86 86),Z163,Z163⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5342 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2095,(R Z6259 u83 83),Z2095,Z2095⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7103 u110 110),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z411 1),Z4750,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1406,(R Z5540 u60 60),Z1406,Z1406⟩,⟨(R u112 Z2285 112),(R Z6558 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u127 Z3291 127),(R Z7426 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z588,(R Z4941 u86 86),Z588,Z588⟩,⟨(R Z1628 u24 24),Z5727,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2598 49),(R Z6738 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3517,(R (R Z7663 u92 92) u110 110),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5086 u60 60) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1879,(R Z5999 u68 68),Z1879,Z1879⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6898 u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3725,Z7782,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4276 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1260,(R Z5376 u86 86),Z1260,Z1260⟩,⟨(R u106 Z2170 106),Z6347,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3163 127),Z7123,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z471,(R Z4798 u86 86),Z471,Z471⟩,⟨Z1497,(R Z5579 u60 60),Z1497,Z1497⟩,⟨Z2356,(R Z6615 u110 110),Z2356,Z2356⟩,⟨Z3323,(R Z7568 u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z646 79),Z4969,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1712,(R Z5766 u60 60),Z1712,Z1712⟩,⟨(R u113 Z2727 113),(R (R Z6806 u68 68) u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3572,(R Z7687 u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),Z5115,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1923,(R Z6054 u92 92),Z1923,Z1923⟩,⟨(R u113 Z2940 113),Z6969,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3773,(R Z7844 u110 110),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3797,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5127,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1932,Z6067,Z1932,Z1932⟩,⟨(R u113 Z2953 113),(R Z6974 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z261,Z4332,Z261,Z261⟩,⟨Z1268,(R Z5387 u86 86),Z1268,Z1268⟩,⟨(R u106 Z2178 106),Z6430,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3177,Z7128,Z3177,Z3177⟩⟩,⟨⟨(R Z485 u42 42),Z4816,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1503,Z5598,Z1503,Z1503⟩,⟨(R (R Z2370 u42 42) u48 48),Z6627,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3328,(R Z7577 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z658 79),Z4979,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1736 u42 42),Z5780,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2739 113),(R (R Z6818 u68 68) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3586,(R Z7693 u110 110),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3842,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1048,Z5156,Z1048,Z1048⟩,⟨(R Z1975 u110 110),Z6110,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2998,Z6996,Z2998,Z2998⟩⟩,⟨⟨(R Z298 u86 86),Z4580,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1301,(R Z5441 u60 60),Z1301,Z1301⟩,⟨Z2224,(R Z6486 u92 92),Z2224,Z2224⟩,⟨Z3225,(R Z7169 u110 110),Z3225,Z3225⟩⟩,⟨⟨Z506,Z4862,Z506,Z506⟩,⟨Z1519,Z5653,Z1519,Z1519⟩,⟨(R u49 Z2522 49),Z6686,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3399,Z7626,Z3399,Z3399⟩⟩,⟨⟨Z703,Z5013,Z703,Z703⟩,⟨Z1791,Z5825,Z1791,Z1791⟩,⟨Z2776,(R (R Z6836 u68 68) u116 116),Z2776,Z2776⟩,⟨Z3639,(R Z7728 u110 110),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3980,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1100 u24 24),(R Z5327 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u104 Z2063 104),(R Z6159 u116 116),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3050 127),(R (R Z7031 u110 110) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4732 u60 60),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1355,(R Z5519 u60 60),Z1355,Z1355⟩,⟨(R u106 Z2270 106),Z6527,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u127 Z3252 127),(R (R Z7349 u83 83) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z565,Z4909,Z565,Z565⟩,⟨(R Z1552 u86 86),Z5709,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2544 49),(R (R Z6719 u68 68) u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3460,(R (R Z7648 u92 92) u110 110),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z734 15),(R Z5056 u60 60),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1832,(R Z5970 u68 68),Z1832,Z1832⟩,⟨(R u127 Z2837 127),(R Z6861 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3686,Z7761,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4100,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5353 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2105 u42 42),Z6310,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3124,(R Z7110 u92 92),Z3124,Z3124⟩⟩,⟨⟨Z429,Z4759,Z429,Z429⟩,⟨Z1469,(R Z5549 u60 60),Z1469,Z1469⟩,⟨Z2300,Z6567,Z2300,Z2300⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7433 u92 92),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R Z613 u68 68),(R (R Z4950 u60 60) u86 86),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u88 Z1647 88),(R Z5750 u60 60),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6747 u68 68),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3531,(R Z7676 u92 92),Z3531,Z3531⟩⟩,⟨⟨Z758,Z5101,Z758,Z758⟩,⟨Z1896,(R (R Z6018 u68 68) u116 116),Z1896,Z1896⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6927 u83 83),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3742,(R Z7792 u110 110),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3811,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 (R u82 Z906 82) 84),Z5137,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z1942,Z6082,Z1942,Z1942⟩,⟨Z2961,(R (R Z6979 u92 92) u116 116),Z2961,Z2961⟩⟩,⟨⟨Z268,Z4423,Z268,Z268⟩,⟨(R Z1282 u81 81),(R Z5394 u86 86),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R u106 Z2185 106) u110 110),Z6445,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z3197,(R Z7142 u116 116),Z3197,Z3197⟩⟩,⟨⟨Z491,(R Z4824 u60 60),Z491,Z491⟩,⟨Z1507,Z5608,Z1507,Z1507⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6662 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3355,(R Z7585 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z671,Z4992,Z671,Z671⟩,⟨(R u106 Z1753 106),Z5787,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2750,(R (R Z6823 u68 68) u92 92),Z2750,Z2750⟩,⟨Z3613,(R Z7702 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1065,Z5162,Z1065,Z1065⟩,⟨(R u104 Z2004 104),(R Z6123 u92 92),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u106 Z3005 106),Z7000,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4600,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1314 u18 18),(R Z5462 u60 60),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2235,Z6494,Z2235,Z2235⟩,⟨(R Z3229 u110 110),(R Z7296 u83 83),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z524 15),Z4871,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1530,Z5663,Z1530,Z1530⟩,⟨(R u113 Z2527 113),(R Z6695 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3417,Z7632,Z3417,Z3417⟩⟩,⟨⟨Z714,Z5020,Z714,Z714⟩,⟨Z1812,Z5831,Z1812,Z1812⟩,⟨Z2800,(R Z6843 u68 68),Z2800,Z2800⟩,⟨Z3645,Z7732,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4020,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),(R Z5331 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6166,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u127 Z3061 127),Z7036,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4738,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5530 u60 60),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u112 Z2275 112),Z6535,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u127 Z3257 127),(R Z7365 u83 83),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z574,Z4918,Z574,Z574⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5717,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),(R Z6726 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3467,(R Z7655 u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z741 15),(R Z5076 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1845 104),(R (R Z5983 u68 68) u92 92),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2849 127),(R (R (R Z6878 u68 68) u110 110) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3701,(R Z7766 u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4152,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1236,(R Z5363 u86 86),Z1236,Z1236⟩,⟨(R u106 Z2112 106),Z6326,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3136 63),(R (R Z7115 u92 92) u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4785 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1479,(R Z5557 u60 60),Z1479,Z1479⟩,⟨Z2339,(R Z6587 u110 110),Z2339,Z2339⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7443,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),Z4955,(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5756,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u20 20),(R (R Z6777 u68 68) u83 83),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3542,(R Z7680 u92 92),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z763 15),Z5105,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1906,(R Z6026 u68 68),Z1906,Z1906⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6937,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3749,Z7810,Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z937,(R Z5146 u60 60),Z937,Z937⟩,⟨(R u104 Z1953 104),(R Z6090 u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2988 u42 42) u60 60),Z6984,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨Z275,Z4520,Z275,Z275⟩,⟨(R Z1287 u81 81),(R Z5409 u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2189,(R Z6454 u92 92),Z2189,Z2189⟩,⟨Z3208,(R Z7149 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z497,Z4839,Z497,Z497⟩,⟨Z1511,Z5616,Z1511,Z1511⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6670,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3375,Z7596,Z3375,Z3375⟩⟩,⟨⟨Z689,(R Z5000 u60 60),Z689,Z689⟩,⟨Z1765,(R Z5794 u60 60),Z1765,Z1765⟩,⟨Z2757,(R (R Z6827 u68 68) u92 92),Z2757,Z2757⟩,⟨Z3617,Z7711,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5167,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u104 Z2010 104),Z6135,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3009,Z7011,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z335 79),Z4632,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u82 Z1323 82),Z5472,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R Z2240 u111 111),Z6510,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u63 Z3238 63),(R (R Z7333 u83 83) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4892 u60 60),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1538,Z5671,Z1538,Z1538⟩,⟨(R u113 Z2532 113),(R Z6706 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3436,(R Z7638 u92 92),Z3436,Z3436⟩⟩,⟨⟨(R Z721 u110 110),(R Z5027 u60 60),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1817,Z5856,Z1817,Z1817⟩,⟨(R Z2804 u86 86),(R Z6848 u68 68),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3661,(R Z7738 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z154,Z4049,Z154,Z154⟩,⟨(R u88 Z1165 88),(R Z5339 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R (R Z6246 u83 83) u92 92),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨Z3100,(R Z7070 u92 92),Z3100,Z3100⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4743,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1395,Z5534,Z1395,Z1395⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6547,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u63 Z3266 63),Z7422,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z585,(R Z4938 u86 86),Z585,Z585⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5723 u60 60),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6730 u68 68),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3503,(R Z7659 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z745 79),(R Z5080 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5991 u68 68),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2859,(R Z6889 u92 92),Z2859,Z2859⟩,⟨Z3716,(R Z7772 u110 110),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4168,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1256,(R Z5372 u86 86),Z1256,Z1256⟩,⟨(R u106 Z2164 106),(R Z6338 u116 116),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u127 Z3153 127),Z7119,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4791 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1494,Z5565,Z1494,Z1494⟩,⟨(R (R Z2344 u110 110) u111 111),Z6607,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3320,(R Z7458 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z630 15),Z4966,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5762,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6784 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3560,(R (R Z7684 u92 92) u110 110),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z787 79),Z5112,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1919,(R Z6038 u83 83),Z1919,Z1919⟩,⟨(R u49 Z2927 49),Z6960,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3767,(R Z7834 u116 116),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,Z5151,Z1025,Z1025⟩,⟨(R u104 Z1962 104),Z6098,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2992,Z6990,Z2992,Z2992⟩⟩,⟨⟨(R Z294 u86 86),(R Z4548 u60 60),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1294,Z5421,Z1294,Z1294⟩,⟨Z2215,(R Z6474 u92 92),Z2215,Z2215⟩,⟨Z3216,Z7165,Z3216,Z3216⟩⟩,⟨⟨(R u106 Z501 106),(R Z4857 u60 60),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1515,Z5624,Z1515,Z1515⟩,⟨(R u49 Z2511 49),(R Z6678 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3393,Z7611,Z3393,Z3393⟩⟩,⟨⟨Z694,Z5009,Z694,Z694⟩,⟨Z1786,Z5806,Z1786,Z1786⟩,⟨Z2768,(R Z6831 u68 68),Z2768,Z2768⟩,⟨Z3632,(R Z7723 u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1086,(R Z5190 u60 60),Z1086,Z1086⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6150,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u63 Z3031 63),(R Z7027 u110 110),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z349,(R Z4688 u60 60),Z349,Z349⟩,⟨(R u82 Z1334 82),(R Z5506 u60 60),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R (R (R Z2263 u42 42) u48 48) u60 60),(R Z6521 u116 116),(R (R (R Z2263 u42 42) u48 48) u60 60),(R (R (R Z2263 u42 42) u48 48) u60 60)⟩,⟨(R u63 Z3247 63),(R (R Z7342 u83 83) u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4905 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1547 u86 86),Z5699,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6713 u68 68),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3454,(R Z7642 u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z728 15),(R Z5045 u60 60),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1822,(R Z5955 u68 68),Z1822,Z1822⟩,⟨(R u63 Z2814 63),(R (R Z6853 u68 68) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3668,(R Z7745 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4080,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5349 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2096,(R (R Z6282 u83 83) u116 116),Z2096,Z2096⟩,⟨(R Z3120 u92 92),Z7106,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4752 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1418 u20 20) u60 60),Z5541,(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨(R u112 Z2286 112),(R Z6559 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u127 Z3292 127),(R Z7429 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z590,(R Z4942 u86 86),Z590,Z590⟩,⟨Z1629,(R Z5730 u60 60),Z1629,Z1629⟩,⟨(R u49 Z2609 49),(R Z6739 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3521,(R Z7665 u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z751 79),(R Z5087 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1880,(R Z6007 u68 68),Z1880,Z1880⟩,⟨(R (R Z2883 u24 24) u40 40),Z6899,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3726,(R Z7787 u110 110),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z244,(R Z4284 u86 86),Z244,Z244⟩,⟨Z1262,(R Z5379 u86 86),Z1262,Z1262⟩,⟨(R u106 Z2171 106),(R Z6402 u92 92),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3164 127),(R Z7124 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4803,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1499,(R Z5584 u60 60),Z1499,Z1499⟩,⟨Z2357,(R Z6618 u116 116),Z2357,Z2357⟩,⟨Z3324,(R Z7573 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),Z4971,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1724,Z5767,Z1724,Z1724⟩,⟨(R u113 Z2731 113),(R Z6807 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3575,Z7688,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z792 79),Z5116,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1924,Z6058,Z1924,Z1924⟩,⟨(R u113 Z2943 113),Z6970,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3774,(R Z7846 u116 116),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3799,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5128,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1933,Z6071,Z1933,Z1933⟩,⟨(R u113 Z2955 113),(R Z6976 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z262,(R Z4364 u60 60),Z262,Z262⟩,⟨Z1273,(R (R Z5388 u60 60) u86 86),Z1273,Z1273⟩,⟨(R u106 Z2182 106),(R Z6435 u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3194,(R Z7134 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z486,Z4817,Z486,Z486⟩,⟨Z1504,Z5599,Z1504,Z1504⟩,⟨(R (R Z2371 u42 42) u48 48),Z6654,(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,⟨Z3351,Z7578,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z659 79),Z4981,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1737 u42 42),(R Z5781 u60 60),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2743 113),(R (R Z6819 u68 68) u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3587,(R Z7694 u116 116),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3843,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,Z5157,Z1049,Z1049⟩,⟨Z1977,Z6119,Z1977,Z1977⟩,⟨Z3002,(R Z6997 u110 110),Z3002,Z3002⟩⟩,⟨⟨(R Z299 u86 86),(R Z4584 u60 60),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1304,Z5443,Z1304,Z1304⟩,⟨Z2229,(R Z6487 u92 92),Z2229,Z2229⟩,⟨(R Z3226 u110 110),(R Z7171 u116 116),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z512,Z4865,Z512,Z512⟩,⟨Z1520,Z5654,Z1520,Z1520⟩,⟨(R u49 Z2524 49),Z6687,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3403,(R (R Z7627 u110 110) u116 116),Z3403,Z3403⟩⟩,⟨⟨Z705,Z5015,Z705,Z705⟩,⟨Z1799,Z5827,Z1799,Z1799⟩,⟨Z2778,(R Z6837 u68 68),Z2778,Z2778⟩,⟨Z3641,(R Z7729 u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4008,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5328 u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6162,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u127 Z3051 127),(R Z7032 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4733,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1356,Z5520,Z1356,Z1356⟩,⟨(R u106 Z2271 106),Z6530,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3253 127),(R (R Z7350 u83 83) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z567,Z4910,Z567,Z567⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5714,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6720 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3462,(R (R Z7649 u92 92) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z735 15),(R Z5073 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1833,(R Z5978 u68 68),Z1833,Z1833⟩,⟨(R u127 Z2841 127),(R (R Z6870 u68 68) u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3688,(R (R Z7763 u110 110) u116 116),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4104,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5354 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2107 u42 42),Z6311,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3125 63),(R Z7112 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4760,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1470,Z5550,Z1470,Z1470⟩,⟨Z2303,Z6571,Z2303,Z2303⟩,⟨(R u127 Z3297 127),Z7434,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4951 u86 86),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1655 u92 92),(R Z5752 u60 60),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2659,(R (R (R Z6767 u68 68) u83 83) u92 92),Z2659,Z2659⟩,⟨Z3536,(R Z7677 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z759 15),Z5102,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1897,(R (R Z6019 u68 68) u116 116),Z1897,Z1897⟩,⟨(R u104 Z2899 104),(R Z6930 u83 83),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3745,(R Z7794 u116 116),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3813,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z5138,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1943,Z6083,Z1943,Z1943⟩,⟨Z2965,(R Z6980 u92 92),Z2965,Z2965⟩⟩,⟨⟨Z269,Z4432,Z269,Z269⟩,⟨(R Z1283 u81 81),(R (R Z5395 u60 60) u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u106 Z2186 106),Z6446,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3199,Z7143,Z3199,Z3199⟩⟩,⟨⟨(R u106 Z492 106),Z4825,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1508,Z5611,Z1508,Z1508⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6663 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3357,Z7586,Z3357,Z3357⟩⟩,⟨⟨Z682,Z4993,Z682,Z682⟩,⟨(R u106 Z1755 106),(R Z5788 u60 60),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2753,(R (R Z6824 u68 68) u92 92),Z2753,Z2753⟩,⟨Z3614,Z7703,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5163 u60 60),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u104 Z2006 104),Z6126,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3006,(R Z7005 u110 110),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z320 15),Z4612,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u82 Z1319 82),Z5464,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R Z2236 u111 111),Z6495,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u63 Z3233 63),(R (R Z7320 u83 83) u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4874 u60 60),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1532,Z5667,Z1532,Z1532⟩,⟨(R u113 Z2528 113),(R Z6699 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3418,(R Z7633 u92 92),Z3418,Z3418⟩⟩,⟨⟨Z718,Z5021,Z718,Z718⟩,⟨Z1813,(R Z5835 u60 60),Z1813,Z1813⟩,⟨(R Z2801 u86 86),(R (R Z6844 u68 68) u110 110),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3647,Z7733,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4028,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1154 u24 24),(R Z5332 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6167,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u127 Z3062 127),(R (R Z7056 u83 83) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 Z383 104),Z4740,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5531,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2276,Z6538,Z2276,Z2276⟩,⟨(R u127 Z3259 127),(R Z7368 u83 83),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z579,(R Z4919 u60 60),Z579,Z579⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5719,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2573 113),(R (R Z6727 u68 68) u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3498,(R (R Z7656 u92 92) u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z742 79),(R Z5077 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1846,(R Z5986 u68 68),Z1846,Z1846⟩,⟨(R u127 Z2850 127),(R (R Z6879 u68 68) u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3703,(R Z7767 u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4153,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1241,(R Z5364 u86 86),Z1241,Z1241⟩,⟨(R u106 Z2113 106),Z6330,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3140 63),(R Z7116 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4786 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1481,Z5558,Z1481,Z1481⟩,⟨Z2341,(R Z6591 u116 116),Z2341,Z2341⟩,⟨Z3317,Z7444,Z3317,Z3317⟩⟩,⟨⟨Z618,Z4956,Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5758,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2671 u20 20) u60 60),(R (R Z6781 u68 68) u92 92),(R (R Z2671 u20 20) u60 60),(R (R Z2671 u20 20) u60 60)⟩,⟨Z3543,(R Z7681 u92 92),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z764 15),Z5106,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1911,(R Z6027 u68 68),Z1911,Z1911⟩,⟨Z2912,Z6941,Z2912,Z2912⟩,⟨Z3756,(R (R Z7812 u110 110) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),Z5147,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1954 104),(R Z6091 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2989 u42 42) u60 60),Z6987,(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨Z282,Z4524,Z282,Z282⟩,⟨Z1288,(R (R Z5415 u60 60) u86 86),Z1288,Z1288⟩,⟨Z2191,(R Z6455 u92 92),Z2191,Z2191⟩,⟨Z3210,Z7151,Z3210,Z3210⟩⟩,⟨⟨(R u106 Z498 106),(R Z4847 u60 60),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1512,Z5619,Z1512,Z1512⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),Z6671,(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨Z3378,(R Z7601 u110 110),Z3378,Z3378⟩⟩,⟨⟨Z690,Z5001,Z690,Z690⟩,⟨Z1770,Z5802,Z1770,Z1770⟩,⟨Z2764,(R (R Z6828 u68 68) u92 92),Z2764,Z2764⟩,⟨Z3618,(R Z7720 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1075 u81 81),(R Z5170 u60 60),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2015,Z6139,Z2015,Z2015⟩,⟨(R u106 Z3010 106),(R Z7012 u110 110),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4640,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1324,(R Z5479 u60 60),Z1324,Z1324⟩,⟨(R Z2241 u111 111),Z6514,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3239 63),(R (R Z7338 u83 83) u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4896 u60 60),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1539,(R Z5678 u60 60),Z1539,Z1539⟩,⟨(R u113 Z2534 113),(R Z6707 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3437,(R (R Z7639 u92 92) u110 110),Z3437,Z3437⟩⟩,⟨⟨(R Z722 u110 110),Z5028,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1818,(R Z5860 u60 60),Z1818,Z1818⟩,⟨(R Z2805 u86 86),(R Z6850 u68 68),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3663,Z7739,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z159,Z4051,Z159,Z159⟩,⟨(R Z1181 u83 83),(R Z5340 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u104 Z2079 104),(R Z6250 u83 83),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3109,Z7081,Z3109,Z3109⟩⟩,⟨⟨Z406,Z4748,Z406,Z406⟩,⟨Z1397,Z5536,Z1397,Z1397⟩,⟨(R u106 Z2282 106),Z6551,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u63 Z3268 63),(R Z7423 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z586,(R Z4939 u86 86),Z586,Z586⟩,⟨Z1606,Z5724,Z1606,Z1606⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6736 u68 68) u92 92),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3505,(R Z7661 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z747 79),(R Z5082 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,(R Z5994 u68 68),Z1871,Z1871⟩,⟨Z2860,Z6890,Z2860,Z2860⟩,⟨Z3719,(R Z7773 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4184 u60 60),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1257,(R Z5373 u86 86),Z1257,Z1257⟩,⟨(R u106 Z2165 106),Z6342,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u127 Z3154 127),Z7120,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4796 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1495,(R Z5575 u60 60),Z1495,Z1495⟩,⟨(R (R Z2345 u110 110) u111 111),Z6610,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3321,Z7481,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z634 15),Z4967,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5763,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),(R (R Z6790 u68 68) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3561,(R (R Z7685 u92 92) u116 116),Z3561,Z3561⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5113 u60 60),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1920,Z6043,Z1920,Z1920⟩,⟨(R u49 Z2932 49),Z6966,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3769,(R (R Z7837 u110 110) u116 116),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1026,Z5152,Z1026,Z1026⟩,⟨(R u104 Z1963 104),Z6099,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u106 Z2994 106),Z6991,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z295,Z4556,Z295,Z295⟩,⟨Z1295,(R Z5429 u60 60),Z1295,Z1295⟩,⟨Z2217,(R (R Z6478 u92 92) u110 110),Z2217,Z2217⟩,⟨Z3218,Z7166,Z3218,Z3218⟩⟩,⟨⟨(R u106 Z503 106),Z4858,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1516,(R Z5630 u60 60),Z1516,Z1516⟩,⟨(R u49 Z2515 49),(R Z6679 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3394,(R Z7619 u110 110),Z3394,Z3394⟩⟩,⟨⟨Z695,(R Z5010 u60 60),Z695,Z695⟩,⟨Z1787,(R Z5814 u60 60),Z1787,Z1787⟩,⟨Z2769,(R Z6833 u68 68),Z2769,Z2769⟩,⟨Z3633,(R Z7724 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3881,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1096,(R Z5192 u60 60),Z1096,Z1096⟩,⟨(R u104 Z2059 104),Z6151,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u63 Z3037 63),(R Z7028 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z353,Z4700,Z353,Z353⟩,⟨(R Z1337 u92 92),(R Z5508 u60 60),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6522 u116 116),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u127 Z3248 127),(R Z7343 u83 83),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4906,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1548 u86 86),(R Z5705 u60 60),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2541,(R (R Z6715 u68 68) u83 83),Z2541,Z2541⟩,⟨Z3455,(R Z7643 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z730 15),(R Z5049 u60 60),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1826,(R Z5958 u68 68),Z1826,Z1826⟩,⟨(R u63 Z2815 63),(R Z6854 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3670,Z7746,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4084,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1217 88),(R (R Z5350 u60 60) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2099,(R Z6286 u83 83),Z2099,Z2099⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7107 u92 92),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z4754,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1420 u20 20) u60 60),Z5542,(R (R Z1420 u20 20) u60 60),(R (R Z1420 u20 20) u60 60)⟩,⟨(R u112 Z2287 112),Z6562,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z7430 u92 92) u110 110),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z595,(R Z4943 u86 86),Z595,Z595⟩,⟨(R Z1630 u24 24),Z5738,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2610 49),(R (R Z6744 u68 68) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3524,(R Z7666 u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z752 79),Z5092,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1892,(R Z6010 u68 68),Z1892,Z1892⟩,⟨(R (R Z2884 u24 24) u40 40),Z6900,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3729,(R Z7788 u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z247,(R Z4304 u86 86),Z247,Z247⟩,⟨Z1264,(R (R Z5380 u60 60) u86 86),Z1264,Z1264⟩,⟨(R u106 Z2172 106),Z6410,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3165 127),(R Z7125 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4811 u60 60),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1500,Z5585,Z1500,Z1500⟩,⟨Z2358,(R Z6619 u116 116),Z2358,Z2358⟩,⟨Z3325,(R (R Z7574 u92 92) u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),Z4976,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1733 u42 42),Z5774,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2732 113),(R Z6813 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3578,Z7689,Z3578,Z3578⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5118,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1929,Z6059,Z1929,Z1929⟩,⟨(R u113 Z2946 113),(R Z6971 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3793,(R (R Z7849 u110 110) u116 116),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29681 ok29681)
