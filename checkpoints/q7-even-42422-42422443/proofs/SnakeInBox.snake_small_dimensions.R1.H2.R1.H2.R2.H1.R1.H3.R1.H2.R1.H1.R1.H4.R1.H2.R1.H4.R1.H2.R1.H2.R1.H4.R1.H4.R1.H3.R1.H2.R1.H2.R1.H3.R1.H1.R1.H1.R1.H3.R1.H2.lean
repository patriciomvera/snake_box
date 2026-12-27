import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s19679 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6346436645261274316816) (lf 57349) (lf 57349)) (node (lf 31338833158153) (lf 990899676537126980) (lf 31338833158153) (lf 31338833158153)) (node (lf 12618104422856248672278) (lf 15570108496) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 974943)) (node (node (lf 2885787659) (lf 1135039055815114776) (lf 2885787659) (lf 2885787659)) (node (lf 837769598262853778) (lf 7231970428395444469768) (lf 837769598262853778) (lf 837769598262853778)) (lf 15906709733) (lf 3326245)) (node (node (lf 46730922074131) (lf 138550008840236) (lf 46730922074131) (lf 46730922074131)) (node (lf 68723839311901) (lf 93468420816916) (lf 68723839311901) (lf 68723839311901)) (lf 16175177957) (lf 3162467)) (node (node (lf 516123) (lf 1135012667535818816) (lf 516123) (lf 516123)) (node (lf 1908935) (lf 1062977062656868388) (lf 1908935) (lf 1908935)) (lf 16913441010) (lf 927831143905607708))) (node (node (node (lf 1204363) (lf 9664659472) (lf 1204363) (lf 1204363)) (node (lf 58827026571307) (lf 882780298318807048) (lf 58827026571307) (lf 58827026571307)) (node (lf 68725718605853) (lf 9002857885863061717048) (lf 68725718605853) (lf 68725718605853)) (lf 8658034753)) (node (node (lf 9887652990688889487364) (lf 119857237147676) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 135801968418983) (lf 9003001974662858768392) (lf 135801968418983) (lf 135801968418983)) (lf 16577781959) (lf 3391803)) (node (node (lf 12282159239) (lf 1135001672419541036) (lf 12282159239) (lf 12282159239)) (node (lf 1135011022429847708) (lf 9002839851673342902292) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16175194347) (lf 3277173)) (node (node (lf 4362346525) (lf 1135039055815180400) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 127554758180906) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 70926621122617) (lf 12886237248))) (node (node (node (lf 13221568645) (lf 11274616856) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 801715503818375176) (lf 24741897609229) (lf 24741897609229)) (node (lf 17181671584) (lf 9003002015344788996178) (lf 17181671584) (lf 17181671584)) (lf 3178765)) (node (node (lf 13892706443) (lf 7084324435803647606824) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023577) (lf 828755793682972684) (lf 66524816023577) (lf 66524816023577)) (lf 1925227) (lf 3342661)) (node (node (lf 12550643867) (lf 12885590080) (lf 12550643867) (lf 12550643867)) (node (lf 106115557171361) (lf 93463857414180) (lf 106115557171361) (lf 106115557171361)) (lf 132507192107241) (lf 3506557)) (node (node (lf 1400995) (lf 120952655151116) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 115461069619256) (lf 113813078204559) (lf 113813078204559)) (lf 16980598971) (lf 102265520816186))) (node (node (node (lf 13356032135) (lf 12885426200) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 107761266884616) (lf 61026049777679) (lf 61026049777679)) (lf 1990891) (lf 3522841)) (node (node (lf 1812111379) (lf 864783493069537320) (lf 1812111379) (lf 1812111379)) (node (lf 138001394393259) (lf 846777889042399244) (lf 138001394393259) (lf 138001394393259)) (lf 15772246187) (lf 3162451)) (node (node (lf 85837127663781805736280076) (lf 14630469718) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459212463387459588) (lf 846777889042399268) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16846332147) (lf 89619862028304)) (node (node (lf 100616656707719) (lf 13154115652) (lf 100616656707719) (lf 100616656707719)) (node (lf 133055538421954) (lf 115461874925636) (lf 133055538421954) (lf 133055538421954)) (lf 139105067245757) (lf 131952334995540)))) (node (node (node (node (lf 155655) (lf 7600815242275805528080) (lf 155655) (lf 155655)) (node (lf 101716168335497) (lf 990900776048754758) (lf 101716168335497) (lf 101716168335497)) (node (lf 67626072694859) (lf 127557442535506) (lf 67626072694859) (lf 67626072694859)) (lf 2105583)) (node (node (lf 2885902347) (lf 9297915703657241051164) (lf 2885902347) (lf 2885902347)) (node (lf 8929061901273685835922) (lf 7453376393276635529224) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16443547845) (lf 3457325)) (node (node (lf 10182981046450943836164) (lf 837764094328520748) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139101174472891) (lf 108861583835156) (lf 139101174472891) (lf 139101174472891)) (lf 16980484325) (lf 3211625)) (node (node (lf 1319063) (lf 981897974504915022) (lf 1319063) (lf 1319063)) (node (lf 15637979273) (lf 107763280150566) (lf 15637979273) (lf 15637979273)) (lf 2023543) (lf 11275624488))) (node (node (node (lf 1089541) (lf 8855301925681393827856) (lf 1089541) (lf 1089541)) (node (lf 129204361732267) (lf 1044909887320064008) (lf 129204361732267) (lf 129204361732267)) (node (lf 16980353243) (lf 9002956965054864048184) (lf 16980353243) (lf 16980353243)) (lf 17249050817)) (node (node (lf 1171471) (lf 7084387479601361141788) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 945837291111350284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1908841) (lf 3375425)) (node (node (lf 31337759285257) (lf 105564793733166) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 9002893894868871446548) (lf 516151) (lf 516151)) (lf 16040943823) (lf 3408249)) (node (node (lf 10805813393) (lf 12818907144) (lf 10805813393) (lf 10805813393)) (node (lf 15906611397) (lf 8707691958588081111082) (lf 15906611397) (lf 15906611397)) (lf 13872528070710259515448) (lf 688195))) (node (node (node (lf 2617319431) (lf 92367030124568) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 891787497707962376) (lf 59926403964941) (lf 59926403964941)) (lf 942183) (lf 3375377)) (node (node (lf 7600842263877932630150) (lf 100066832859176) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416630952) (lf 11945787404) (lf 12416630952) (lf 12416630952)) (lf 7449960523) (lf 3293511)) (node (node (lf 12550627467) (lf 12885884992) (lf 12550627467) (lf 12550627467)) (node (lf 9445602264933595545760) (lf 12348489764) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 132507124990184) (lf 3408255)) (node (node (lf 10773348923201055662114) (lf 1564708) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 130855776895118) (lf 134152767569976) (lf 130855776895118) (lf 130855776895118)) (lf 16846250171) (lf 927847087293972544))) (node (node (node (lf 13745036271621) (lf 14630469656) (lf 13745036271621) (lf 13745036271621)) (node (lf 131403384971407) (lf 115457848393736) (lf 131403384971407) (lf 131403384971407)) (lf 8929278100447367282850) (lf 3440925)) (node (node (lf 5570453523) (lf 92367030485032) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150620029082) (lf 1062950674377408524) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 68727060930605) (lf 3424599)) (node (node (lf 121506840682645) (lf 14630715482) (lf 121506840682645) (lf 121506840682645)) (node (lf 1876165) (lf 1044936275599491108) (lf 1876165) (lf 1876165)) (lf 16577880243) (lf 1134996725959720976)) (node (node (lf 6715398561535624495238) (lf 13556768842) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1089990970752647314) (lf 134153572876356) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 139104664527069) (lf 702640708586242064)))) (node (node (node (node (lf 1138821) (lf 94567664025616) (lf 1138821) (lf 1138821)) (node (lf 101166412513416) (lf 1062964968028889170) (lf 101166412513416) (lf 101166412513416)) (node (lf 121510733439179) (lf 134155183489116) (lf 121510733439179) (lf 121510733439179)) (lf 2023663)) (node (node (lf 11476885643) (lf 774704903586414620) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407855654) (lf 8117477194329896861704) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7047274535) (lf 3506479)) (node (node (lf 10000416900) (lf 864785692227010604) (lf 10000416900) (lf 10000416900)) (node (lf 106115557073053) (lf 127553281785876) (lf 106115557073053) (lf 106115557073053)) (lf 1957999) (lf 3244397)) (node (node (lf 1269903) (lf 113257751429198) (lf 1269903) (lf 1269903)) (node (lf 12175256455500754599946) (lf 134151559610406) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8121147447) (lf 864785697394393132))) (node (node (node (lf 4630585349) (lf 79172890951696) (lf 4630585349) (lf 4630585349)) (node (lf 129205167055019) (lf 7231790284410349322248) (lf 129205167055019) (lf 129205167055019)) (node (lf 2072797) (lf 8117513251714218213436) (lf 2072797) (lf 2072797)) (lf 3162371)) (node (node (lf 5301723147) (lf 864776898415689756) (lf 5301723147) (lf 5301723147)) (node (lf 35737953558569) (lf 101158828146700) (lf 35737953558569) (lf 35737953558569)) (lf 13282196226605860044840) (lf 3506497)) (node (node (lf 10330428900450345582600) (lf 12214501430) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564855) (lf 1098959680724140052) (lf 1564855) (lf 1564855)) (lf 16040714415) (lf 3539321)) (node (node (lf 1319057) (lf 909801897895477256) (lf 1319057) (lf 1319057)) (node (lf 15839494346) (lf 11946033202) (lf 15839494346) (lf 15839494346)) (lf 2056315) (lf 16107462768))) (node (node (node (lf 4765048839) (lf 837764092583575576) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723149) (lf 990866690986508296) (lf 59927477723149) (lf 59927477723149)) (lf 1925349) (lf 3178773)) (node (node (lf 10035389081661512728588) (lf 11274977320) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 67624059232307) (lf 13288128524) (lf 67624059232307) (lf 67624059232307)) (lf 16040960235) (lf 3293515)) (node (node (lf 15944730714125) (lf 119860592590926) (lf 15944730714125) (lf 15944730714125)) (node (lf 581699) (lf 13556596772) (lf 581699) (lf 581699)) (lf 1990771) (lf 1335363)) (node (node (lf 1368103) (lf 891817740988891178) (lf 1368103) (lf 1368103)) (node (lf 184725470322766) (lf 12617121852) (lf 184725470322766) (lf 184725470322766)) (lf 68727732084845) (lf 1135012670153392192))) (node (node (node (lf 9731907719) (lf 864791188308672536) (lf 9731907719) (lf 9731907719)) (node (lf 1071961176664227982) (lf 134149546344456) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7047258181) (lf 3473695)) (node (node (lf 14161191059) (lf 7084333445201925619756) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026797) (lf 1062957271447273484) (lf 35738222026797) (lf 35738222026797)) (lf 13429788191944845590572) (lf 3359067)) (node (node (lf 990879889489084564) (lf 16912449656) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736546106338197510) (lf 990899676335603748) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9224480056519836713138) (lf 548888)) (node (node (lf 8486322024707295297670) (lf 14765514844) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135158341) (lf 134153707094086) (lf 64327135158341) (lf 64327135158341)) (lf 9445872513900345131228) (lf 79170474541072)))) (node (node (node (node (lf 1138823) (lf 9664364560) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468488) (lf 74769206706184) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1126020317460381850) (lf 7231952437086679138354) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 8658067577)) (node (node (lf 24740957888523) (lf 105563585773596) (lf 24740957888523) (lf 24740957888523)) (node (lf 135802102669491) (lf 8117513223126915891208) (lf 135802102669491) (lf 135802102669491)) (lf 16577798375) (lf 3424567)) (node (node (lf 3691192343) (lf 927836086876094508) (lf 3691192343) (lf 3691192343)) (node (lf 864795044787617948) (lf 7231952420594004721684) (lf 864795044787617948) (lf 864795044787617948)) (lf 7584210991) (lf 3457393)) (node (node (lf 855771900466610318) (lf 1080983764853276756) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 14698537163) (lf 101166478721066) (lf 14698537163) (lf 14698537163)) (lf 135805928259766) (lf 1135001675037114412))) (node (node (node (lf 2483200005) (lf 10469212184) (lf 2483200005) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 7748299118475156291592) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 778327) (lf 8707908145663846449220) (lf 778327) (lf 778327)) (lf 3285391)) (node (node (lf 9731956871) (lf 981870486714236956) (lf 9731956871) (lf 9731956871)) (node (lf 66524279136297) (lf 134148203511820) (lf 66524279136297) (lf 66524279136297)) (lf 16175145189) (lf 3195205)) (node (node (lf 6107389979) (lf 12482936890) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 11140382756) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 62129856946257) (lf 3375485)) (node (node (lf 319523) (lf 1564684) (lf 319523) (lf 319523)) (node (lf 44535523139655) (lf 107764488110136) (lf 44535523139655) (lf 44535523139655)) (lf 114248065300118170422165562) (lf 927841589735833654))) (node (node (node (lf 11208351879) (lf 1135001672419213336) (lf 11208351879) (lf 11208351879)) (node (lf 129754989961386) (lf 93467615510536) (lf 129754989961386) (lf 129754989961386)) (lf 1925351) (lf 3375385)) (node (node (lf 9731948680) (lf 11275272232) (lf 9731948680) (lf 9731948680)) (node (lf 103916399648939) (lf 14764703756) (lf 103916399648939) (lf 103916399648939)) (lf 16040943819) (lf 3178833)) (node (node (lf 51131384569877) (lf 14630469716) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 15570108452) (lf 1630403) (lf 1630403)) (lf 7852679219) (lf 10939924496)) (node (node (lf 88859811084653856798556166) (lf 12819300408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 129754989428796) (lf 1728595) (lf 1728595)) (lf 114852675792889672658419804) (lf 1080977167783411747))) (node (node (node (lf 11342585993) (lf 113255469662232) (lf 11342585993) (lf 11342585993)) (node (lf 102816619585683) (lf 828737103596027912) (lf 102816619585683) (lf 102816619585683)) (lf 7315693605) (lf 3195173)) (node (node (lf 14161240211) (lf 11543412780) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860077) (lf 1098993765584617484) (lf 68723570860077) (lf 68723570860077)) (lf 132507057873069) (lf 3277149)) (node (node (lf 990895282853224596) (lf 1135009369000935482) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1035941177349128326) (lf 129749620490276) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13724918087124272316500) (lf 13087506460)) (node (node (lf 57727112241189) (lf 16376127604) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132995510293) (lf 129755928952906) (lf 51132995510293) (lf 51132995510293)) (lf 9445872510601273245884) (lf 6198808649475800924176))))) (node (node (node (node (node (lf 90117) (lf 92368640737296) (lf 90117) (lf 90117)) (node (lf 57728185999397) (lf 1062957271447494724) (lf 57728185999397) (lf 57728185999397)) (node (lf 12618104422856248573974) (lf 15838576720) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 115457138689183988937637950)) (node (node (lf 5033271307) (lf 92369446043676) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376620322978) (lf 9002857859474782650376) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 16443580645) (lf 3162407)) (node (node (lf 46731190542357) (lf 7084369473998944649260) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570745373) (lf 101165002326036) (lf 68723570745373) (lf 68723570745373)) (lf 16980517101) (lf 3309923)) (node (node (lf 778263) (lf 981890277923536960) (lf 778263) (lf 778263)) (node (lf 1630345) (lf 93469628776486) (lf 1630345) (lf 1630345)) (lf 16443654372) (lf 89620667334684))) (node (node (node (lf 1335443) (lf 138548129792016) (lf 1335443) (lf 1335443)) (node (lf 58827026554891) (lf 891787497707765768) (lf 58827026554891) (lf 58827026554891)) (node (lf 68725718556701) (lf 7748515317645549535288) (lf 68725718556701) (lf 68725718556701)) (lf 8657969217)) (node (node (lf 9887652997286160605194) (lf 131951865233436) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 135801968320663) (lf 81366276538380) (lf 135801968320663) (lf 135801968320663)) (lf 16577781927) (lf 3440955)) (node (node (lf 13745439023113) (lf 94566053756972) (lf 13745439023113) (lf 13745439023113)) (node (lf 1135012671898615964) (lf 8117414150532183326740) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 16175194343) (lf 3309941)) (node (node (lf 2214797329) (lf 74773166129160) (lf 2214797329) (lf 2214797329)) (node (lf 14832722117) (lf 129753781469226) (lf 14832722117) (lf 14832722117)) (lf 66528306077753) (lf 13825761358))) (node (node (node (lf 13221666949) (lf 819747494782369816) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 828737101985251336) (lf 59926403964965) (lf 59926403964965)) (lf 843877) (lf 3244301)) (node (node (lf 11745222791) (lf 774711500521963560) (lf 11745222791) (lf 11745222791)) (node (lf 66524279021593) (lf 882798990016725004) (lf 66524279021593) (lf 66524279021593)) (lf 7449976939) (lf 3162439)) (node (node (lf 14698127515) (lf 12885606464) (lf 14698127515) (lf 14698127515)) (node (lf 141300197728441) (lf 945849385739436068) (lf 141300197728441) (lf 141300197728441)) (lf 141303419347177) (lf 3539325)) (node (node (lf 1466531) (lf 105013293219860) (lf 1466531) (lf 1466531)) (node (lf 131405532684431) (lf 120958627840056) (lf 131405532684431) (lf 131405532684431)) (lf 16846315739) (lf 981886984287633466))) (node (node (node (lf 7305658333200028598407) (lf 13825064984) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594852366) (lf 108860778528776) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1925283) (lf 3244315)) (node (node (lf 3422724115) (lf 864783495485456424) (lf 3422724115) (lf 3422724115)) (node (lf 102816351084699) (lf 882806686598234124) (lf 102816351084699) (lf 102816351084699)) (lf 1941613) (lf 3227987)) (node (node (lf 103914386186389) (lf 16107044950) (lf 103914386186389) (lf 103914386186389)) (node (lf 1459221259480481796) (lf 882806686598234148) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16443662547) (lf 89619862044688)) (node (node (lf 127005875314855) (lf 13289119814) (lf 127005875314855) (lf 127005875314855)) (node (lf 119860928987282) (lf 120959433146436) (lf 119860928987282) (lf 119860928987282)) (lf 139105067180221) (lf 138549404860500)))) (node (node (node (node (lf 155659) (lf 756683907872915472) (lf 155659) (lf 155659)) (node (lf 128105521160359) (lf 111063492853834) (lf 128105521160359) (lf 128105521160359)) (node (lf 67626072694811) (lf 134154512400466) (lf 67626072694811) (lf 67626072694811)) (lf 2105535)) (node (node (lf 5033385995) (lf 94568469331996) (lf 5033385995) (lf 5033385995)) (node (lf 1499191) (lf 8117459179931387346952) (lf 1499191) (lf 1499191)) (lf 1892455) (lf 3359023)) (node (node (lf 85771907383428) (lf 9297996777246626889772) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399599773) (lf 9932767252) (lf 103916399599773) (lf 103916399599773)) (lf 15906676909) (lf 3228009)) (node (node (lf 1319055) (lf 113257751412814) (lf 1319055) (lf 1319055)) (node (lf 1908873) (lf 11140726822) (lf 1908873) (lf 1908873)) (lf 8121147507) (lf 11544059948))) (node (node (node (lf 872488965) (lf 864770301345923088) (lf 872488965) (lf 872488965)) (node (lf 102815948431499) (lf 1098953083653816328) (lf 102815948431499) (lf 102815948431499)) (node (lf 14832853149) (lf 7748515319844572790844) (lf 14832853149) (lf 14832853149)) (lf 2105585)) (node (node (lf 1140973579) (lf 837755298235498524) (lf 1140973579) (lf 1140973579)) (node (lf 9076653869361651826838) (lf 990873288056143884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 66528037642281) (lf 3408193)) (node (node (lf 10330320810210796666888) (lf 11677630510) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516143) (lf 945837291111841812) (lf 516143) (lf 516143)) (lf 16040943791) (lf 3424633)) (node (node (lf 12953329821) (lf 9127583752) (lf 12953329821) (lf 12953329821)) (node (lf 129757137682628) (lf 8707746001783609655338) (lf 129757137682628) (lf 129757137682628)) (lf 13872496543863466164280) (lf 1597524))) (node (node (node (lf 4764803079) (lf 1134999473395925016) (lf 4764803079) (lf 4764803079)) (node (lf 33538124849165) (lf 909801896485879816) (lf 33538124849165) (lf 33538124849165)) (lf 942187) (lf 3457297)) (node (node (lf 1187857) (lf 102265856147496) (lf 1187857) (lf 1187857)) (node (lf 105565532897448) (lf 12348489740) (lf 105565532897448) (lf 105565532897448)) (lf 8255266891) (lf 3162443)) (node (node (lf 14698111115) (lf 138551351017536) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231151776) (lf 12616957988) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 140753663541484) (lf 3441023)) (node (node (lf 88255274378863047984037892) (lf 108858027065380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130855776862350) (lf 107764756545596) (lf 130855776862350) (lf 130855776862350)) (lf 16846119099) (lf 105564055699520))) (node (node (node (lf 22541666230281) (lf 16107044888) (lf 22541666230281) (lf 22541666230281)) (node (lf 855780147877691534) (lf 120955406614536) (lf 855780147877691534) (lf 855780147877691534)) (lf 1876069) (lf 3490077)) (node (node (lf 10134659219) (lf 1134999473396285480) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 1044938474622779404) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 13429788193594314408036) (lf 3473751)) (node (node (lf 121508719763613) (lf 138553095848026) (lf 121508719763613) (lf 121508719763613)) (node (lf 1613957) (lf 882808885621522468) (lf 1613957) (lf 1613957)) (lf 16846315731) (lf 94568939094040)) (node (node (lf 8486322024707362447522) (lf 655423) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132995625029) (lf 13288210502) (lf 51132995625029) (lf 51132995625029)) (lf 139104664527037) (lf 756683904919994384)))) (node (node (node (node (lf 1204357) (lf 774698306382430224) (lf 1204357) (lf 1204357)) (node (lf 127555698237606) (lf 1044956066809110620) (lf 127555698237606) (lf 127555698237606)) (node (lf 1126020867820241098) (lf 129757942218856) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 1958079)) (node (node (lf 13624369291) (lf 774704905868115996) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407757334) (lf 8560199052099731406856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7986798663) (lf 3162419)) (node (node (lf 85771907383428) (lf 8043645201829859950636) (lf 85771907383428) (lf 85771907383428)) (node (lf 139101174472877) (lf 129752305074196) (lf 139101174472877) (lf 139101174472877)) (lf 7584211051) (lf 3211631)) (node (node (lf 1564827) (lf 1135020364117229646) (lf 1564827) (lf 1564827)) (node (lf 12175328513094792527882) (lf 8560118003799113007142) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7986667575) (lf 927836092177694764))) (node (node (node (lf 1409392645) (lf 9298239956233342550032) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 7305577260705321746440) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1810589) (lf 8117513256112264724548) (lf 1810589) (lf 1810589)) (lf 3187075)) (node (node (lf 5301723143) (lf 9298023790048298139676) (lf 5301723143) (lf 5301723143)) (node (lf 35737953558553) (lf 107756703219724) (lf 35737953558553) (lf 35737953558553)) (lf 13282196226605860028456) (lf 3522881)) (node (node (lf 1269787) (lf 12214517814) (lf 1269787) (lf 1269787)) (node (lf 1564847) (lf 8117513229723985657876) (lf 1564847) (lf 1564847)) (lf 8855513644349823500462) (lf 3162491)) (node (node (lf 1581217) (lf 990866690986729480) (lf 1581217) (lf 1581217)) (node (lf 129757137682628) (lf 115460666966066) (lf 129757137682628) (lf 129757137682628)) (lf 8389615707) (lf 1597560))) (node (node (node (lf 9597689991) (lf 864785690750451736) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865973856010252) (lf 1044909887320260616) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 1990885) (lf 3277077)) (node (node (lf 10035389081661512728584) (lf 11274993704) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 67623924883483) (lf 13556596748) (lf 67623924883483) (lf 67623924883483)) (lf 16846266603) (lf 3457359)) (node (node (lf 18143888187405) (lf 13825409102) (lf 18143888187405) (lf 18143888187405)) (node (lf 614467) (lf 655396) (lf 614467) (lf 614467)) (lf 7986913395) (lf 89619861536784)) (node (node (lf 30239724216359) (lf 105014769614890) (lf 30239724216359) (lf 30239724216359)) (node (lf 184723389923344) (lf 115461338054716) (lf 184723389923344) (lf 184723389923344)) (lf 70926889558125) (lf 113260637093966))) (node (node (node (lf 11342520455) (lf 100063611633688) (lf 11342520455) (lf 11342520455)) (node (lf 11289920815357227327522) (lf 801715505831755784) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 7047258149) (lf 3490079)) (node (node (lf 12013723795) (lf 783720898799976492) (lf 12013723795) (lf 12013723795)) (node (lf 35738222026781) (lf 1098986069003108364) (lf 35738222026781) (lf 35738222026781)) (lf 13429788193594314358828) (lf 3391835)) (node (node (lf 8117414157133615939732) (lf 864791192066850870) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736550504384708614) (lf 1044942872669356068) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2007157) (lf 113260637044760)) (node (node (lf 1384489) (lf 15570821224) (lf 1384489) (lf 1384489)) (node (lf 46734814781461) (lf 13556645962) (lf 46734814781461) (lf 46734814781461)) (lf 9445872513900345000124) (lf 1080943082922508304)))) (node (node (node (node (lf 1204359) (lf 9664380944) (lf 1204359) (lf 1204359)) (node (lf 127555698237576) (lf 9126903816) (lf 127555698237576) (lf 127555698237576)) (node (lf 1810525) (lf 7231970454783723536440) (lf 1810525) (lf 1810525)) (lf 8658067569)) (node (node (lf 24740957921293) (lf 113260167282716) (lf 24740957921293) (lf 24740957921293)) (node (lf 101717107859607) (lf 8560235080896750436360) (lf 101717107859607) (lf 101717107859607)) (lf 15638257831) (lf 3473719)) (node (node (lf 5838675991) (lf 94563772039212) (lf 5838675991) (lf 5838675991)) (node (lf 1135012671898730668) (lf 828743700665794580) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 7449960527) (lf 3482023)) (node (node (lf 1318945) (lf 138546787582036) (lf 1318945) (lf 1318945)) (node (lf 15772278987) (lf 103365502009386) (lf 15772278987) (lf 15772278987)) (lf 66528440393833) (lf 11678277678))) (node (node (node (lf 4630683653) (lf 864776894657298456) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 8117233999950018412552) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 778319) (lf 990907372917112912) (lf 778319) (lf 778319)) (lf 3318163)) (node (node (lf 11745239183) (lf 94569274638376) (lf 11745239183) (lf 11745239183)) (node (lf 66524279136281) (lf 11140382732) (lf 66524279136281) (lf 66524279136281)) (lf 15638241449) (lf 3227973)) (node (node (lf 85232590957988797898440714) (lf 12483231802) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 96718788228421268288241696) (lf 828753594659684388) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 62129722695761) (lf 3391869)) (node (node (lf 352291) (lf 778252) (lf 352291) (lf 352291)) (node (lf 100949364644900102929465358) (lf 108863999754296) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980599027) (lf 1080963977066709046))) (node (node (node (lf 13355835527) (lf 11677319192) (lf 13355835527) (lf 13355835527)) (node (lf 15839109290) (lf 6567806576947399835656) (lf 15839109290) (lf 15839109290)) (lf 1990887) (lf 3408153)) (node (node (lf 10738606222) (lf 138549740404776) (lf 10738606222) (lf 10738606222)) (node (lf 103916399648923) (lf 15570108428) (lf 103916399648923) (lf 103916399648923)) (lf 16040943787) (lf 3211601)) (node (node (lf 51131384569869) (lf 16107044948) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663171) (lf 15838576676) (lf 1663171) (lf 1663171)) (lf 8255332435) (lf 819744752043212816)) (node (node (lf 100617059377319) (lf 12348809272) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033618231379) (lf 108864805060676) (lf 50033618231379) (lf 50033618231379)) (lf 114852675792889672658288700) (lf 113260637388878))) (node (node (node (lf 756683911430455428) (lf 1135020364117164056) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 133603213631667) (lf 7748461248061741924360) (lf 133603213631667) (lf 133603213631667)) (lf 7852564549) (lf 3227941)) (node (node (lf 14161436819) (lf 11543429164) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860061) (lf 1098999263142838284) (lf 68723570860061) (lf 68723570860061)) (lf 16980484331) (lf 3293533)) (node (node (lf 270359) (lf 927847082126590016) (lf 270359) (lf 270359)) (node (lf 1630405) (lf 990907372917112868) (lf 1630405) (lf 1630405)) (lf 13724936101522781798484) (lf 819744752848519196)) (node (node (lf 31338833174537) (lf 16375513183) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327672045589) (lf 134153975529546) (lf 64327672045589) (lf 64327672045589)) (lf 1056887) (lf 85771570872336))))) (node (node (node (node (node (lf 548869) (lf 6715371526736136437776) (lf 548869) (lf 548869)) (node (lf 57727112224777) (lf 909835982755938374) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794139) (lf 16375513168) (lf 1794139) (lf 1794139)) (lf 2105595)) (node (node (lf 2885804043) (lf 7084306414808068325404) (lf 2885804043) (lf 2885804043)) (node (lf 1089971177395601554) (lf 7748515291257270468616) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 16443613413) (lf 3309867)) (node (node (lf 10182728842672787832836) (lf 819749695819005996) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115557187757) (lf 103364025614356) (lf 106115557187757) (lf 106115557187757)) (lf 139104396091565) (lf 3342691)) (node (node (lf 86441664369572614215221262) (lf 9298239982621621616704) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1908933) (lf 101166210285606) (lf 1908933) (lf 1908933)) (lf 138554908754148) (lf 981874339434151964))) (node (node (node (lf 1597587) (lf 819734302656217104) (lf 1597587) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 909801896485683208) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1567303803656110108) (lf 9002893914660080746552) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 17249050865)) (node (node (lf 9887652997285959254020) (lf 10469965852) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7010591510958326464662) (lf 9932275724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15503777959) (lf 3506491)) (node (node (lf 31337759301641) (lf 1135001672419557420) (lf 31337759301641) (lf 31337759301641)) (node (lf 532543) (lf 7748515297854340235284) (lf 532543) (lf 532543)) (lf 16175194319) (lf 3252619)) (node (node (lf 4362346521) (lf 105012487553032) (lf 4362346521) (lf 4362346521)) (node (lf 15906463941) (lf 134151828045866) (lf 15906463941) (lf 15906463941)) (lf 13872528070710259515496) (lf 688163))) (node (node (node (lf 107762072748165) (lf 864783491727163416) (lf 107762072748165) (lf 107762072748165)) (node (lf 33538124898317) (lf 846751500763168776) (lf 33538124898317) (lf 33538124898317)) (lf 876645) (lf 3293453)) (node (node (lf 13892706439) (lf 8043555127638289121320) (lf 13892706439) (lf 13892706439)) (node (lf 106115288719529) (lf 945849385739436044) (lf 106115288719529) (lf 106115288719529)) (lf 7315742795) (lf 3211591)) (node (node (lf 12550627475) (lf 119859653066816) (lf 12550627475) (lf 12550627475)) (node (lf 869299194305118368) (lf 1098971775351734308) (lf 869299194305118368) (lf 869299194305118368)) (lf 1153054011731837160) (lf 3359103)) (node (node (lf 55528357437477) (lf 1062930883168428052) (lf 55528357437477) (lf 55528357437477)) (node (lf 130855776895174) (lf 127555697705016) (lf 130855776895174) (lf 130855776895174)) (lf 16846315707) (lf 1080966176089964602))) (node (node (node (lf 1122313) (lf 688152) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594819598) (lf 111059801817096) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1990851) (lf 3375389)) (node (node (lf 5570207763) (lf 9298023796645367906344) (lf 5570207763) (lf 5570207763)) (node (lf 7010609527555859234970) (lf 101160438923276) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 68727060930667) (lf 3359063)) (node (node (lf 121508719730843) (lf 983126) (lf 121508719730843) (lf 121508719730843)) (node (lf 11953940565910645915652) (lf 101160438923300) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16443662515) (lf 981874338628845584)) (node (node (lf 100617059360903) (lf 13288333382) (lf 100617059360903) (lf 100617059360903)) (node (lf 133055068520594) (lf 127556503011396) (lf 133055068520594) (lf 133055068520594)) (lf 141304224719085) (lf 1080983768276009050)))) (node (node (node (node (lf 77978150488493595035746308) (lf 756683910288834576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 115461539381328) (lf 128104447402121) (lf 128104447402121)) (node (lf 104576584825608357357961242) (lf 127558113624156) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056439)) (node (node (lf 5033517067) (lf 7084324429206577840156) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796967) (lf 8560181037701221892104) (lf 31339772796967) (lf 31339772796967)) (lf 7449944167) (lf 3408175)) (node (node (lf 85771907383428) (lf 7600923344060025405484) (lf 85771907383428) (lf 85771907383428)) (node (lf 139100906021037) (lf 115458653700116) (lf 139100906021037) (lf 139100906021037)) (lf 16980484269) (lf 3309929)) (node (node (lf 1564833) (lf 981897974504931406) (lf 1564833) (lf 1564833)) (node (lf 127556637982856) (lf 127554489745446) (lf 127556637982856) (lf 127556637982856)) (lf 8121147495) (lf 819749701120606252))) (node (node (node (lf 1409359877) (lf 9298023783451228373008) (lf 1409359877) (lf 1409359877)) (node (lf 129205167038635) (lf 666607514057605128) (lf 129205167038635) (lf 129205167038635)) (node (lf 16980353243) (lf 8117450201319434911804) (lf 16980353243) (lf 16980353243)) (lf 17248952513)) (node (node (lf 3154255887) (lf 9297996768450533867548) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 1098959680723648524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13282160193960349040680) (lf 3440961)) (node (node (lf 10330428900450345598996) (lf 11677925422) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1581247) (lf 990873288056635412) (lf 1581247) (lf 1581247)) (lf 16040911055) (lf 3449251)) (node (node (lf 1319069) (lf 882780300131205128) (lf 1319069) (lf 1319069)) (node (lf 14765605060) (lf 1062942977796210730) (lf 14765605060) (lf 14765605060)) (lf 13872528070710259417144) (lf 1335382))) (node (node (node (lf 4764852231) (lf 11543085080) (lf 4764852231) (lf 4764852231)) (node (lf 59927477723173) (lf 74772159692808) (lf 59927477723173) (lf 59927477723173)) (lf 106994141370981130044981282) (lf 3490065)) (node (node (lf 44531361898505) (lf 105564391079976) (lf 44531361898505) (lf 44531361898505)) (node (lf 12886417576) (lf 12616957964) (lf 12886417576) (lf 12886417576)) (lf 8255266859) (lf 3195211)) (node (node (lf 14698373275) (lf 13825114190) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231119008) (lf 13153894436) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 140753663541480) (lf 3506559)) (node (node (lf 10773348921001831055364) (lf 12819152934) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1071970524325265550) (lf 108864268189756) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 9298289549712696230074) (lf 981890282822516800))) (node (node (node (lf 9740061023700435124228) (lf 983064) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1071961176664260774) (lf 127552476479496) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 7315726437) (lf 3522845)) (node (node (lf 10403094675) (lf 1134999473396301864) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 1098981670956531724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 13429734148749317144620) (lf 3490135)) (node (node (lf 121508719730837) (lf 16107110512) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630279) (lf 1098981670956531748) (lf 1630279) (lf 1630279)) (lf 16846315699) (lf 286744)) (node (node (lf 8486285992611741450374) (lf 1564752) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327672045651) (lf 120959567364166) (lf 64327672045651) (lf 64327672045651)) (lf 139104664395965) (lf 9663873040)))) (node (node (node (node (lf 1335429) (lf 100065222246416) (lf 1335429) (lf 1335429)) (node (lf 127554691580040) (lf 1062970465587028060) (lf 127554691580040) (lf 127554691580040)) (node (lf 1126020867820241050) (lf 134155988795496) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 1153058960071049406)) (node (node (lf 13624500363) (lf 100066027552796) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957927) (lf 990866690986868744) (lf 101717107957927) (lf 101717107957927)) (lf 6912794663) (lf 3326259)) (node (node (lf 10470203524) (lf 864785694508711980) (lf 10470203524) (lf 10470203524)) (node (lf 139101174472861) (lf 134150351650836) (lf 139101174472861) (lf 139101174472861)) (lf 7584211047) (lf 3285391)) (node (node (lf 1237135) (lf 1135020364117508174) (lf 1237135) (lf 1237135)) (node (lf 12175328519691862294538) (lf 7305757421183091310630) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16577880247) (lf 94568939421740))) (node (node (node (lf 2483134469) (lf 756690501989793816) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695816810658) (lf 7453151213295266594824) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16980353181) (lf 9002956971651933814852) (lf 16980353181) (lf 16980353181)) (lf 3219847)) (node (node (lf 5301985295) (lf 927827290917290012) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023607) (lf 5369004044) (lf 66524816023607) (lf 66524816023607)) (lf 16175145191) (lf 3547567)) (node (node (lf 3959660571) (lf 12214796342) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 9002956945263654748180) (lf 1581121) (lf 1581121)) (lf 1974385) (lf 3187075)) (node (node (lf 1335331) (lf 990866691188293640) (lf 1335331) (lf 1335331)) (node (lf 15839494340) (lf 129754318340146) (lf 15839494340) (lf 15839494340)) (lf 8389615675) (lf 16912769148))) (node (node (node (lf 10134560903) (lf 94563637493784) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884139) (lf 1098953083654012936) (lf 130304812884139) (lf 130304812884139)) (lf 1876163) (lf 3293461)) (node (node (lf 87970662170760) (lf 119858042454056) (lf 87970662170760) (lf 87970662170760)) (node (lf 94905178124558541550665754) (lf 655372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15906726091) (lf 3490127)) (node (node (lf 33537050976269) (lf 138552290541646) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 14093533220) (lf 680003) (lf 680003)) (lf 8255348851) (lf 734172510832263184)) (node (node (lf 56628003282983) (lf 12819251250) (lf 56628003282983) (lf 56628003282983)) (node (lf 1513271052884099088) (lf 120958896275516) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 68727329366109) (lf 113260637110350))) (node (node (node (lf 9731907717) (lf 105561169854488) (lf 9731907717) (lf 9731907717)) (node (lf 11289920813158002606098) (lf 7305739390291907379208) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7852630117) (lf 3522847)) (node (node (lf 14161207443) (lf 102266124582956) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311931) (lf 129749620490252) (lf 68723839311931) (lf 68723839311931)) (lf 139104396091627) (lf 3490139)) (node (node (lf 990895282853224602) (lf 864793388674187322) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 15503843527) (lf 1062957271447273508) (lf 15503843527) (lf 15503843527)) (lf 68727597867093) (lf 774708756574732316)) (node (node (lf 31338833174565) (lf 15839256684) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327135158293) (lf 120959835799626) (lf 64327135158293) (lf 64327135158293)) (lf 9445872513899808129212) (lf 79172890460176)))) (node (node (node (node (lf 1335431) (lf 119856431841296) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 801715503818178568) (lf 1400875) (lf 1400875)) (node (lf 68725718605909) (lf 846777890384609336) (lf 68725718605909) (lf 68725718605909)) (lf 8658067521)) (node (node (lf 80999653353768227677749252) (lf 10469670940) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135802102669479) (lf 9002956938666584981512) (lf 135802102669479) (lf 135802102669479)) (lf 16040911047) (lf 3522871)) (node (node (lf 5838921751) (lf 1080958476085788716) (lf 5838921751) (lf 5838921751)) (node (lf 1135012671898730652) (lf 7748461254658811691028) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 7449731119) (lf 3539313)) (node (node (lf 2214830105) (lf 119854821228630) (lf 2214830105) (lf 2214830105)) (node (lf 13893197963) (lf 107763548586026) (lf 13893197963) (lf 13893197963)) (lf 66528440393785) (lf 12215148598))) (node (node (node (lf 4630814725) (lf 85769960259608) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 9002677715489687502856) (lf 1417261) (lf 1417261)) (node (lf 2105565) (lf 1098993765584617552) (lf 2105565) (lf 2105565)) (lf 3211529)) (node (node (lf 13892722831) (lf 6715389554328785485864) (lf 13892722831) (lf 13892722831)) (node (lf 35737953443865) (lf 828753594659684364) (lf 35737953443865) (lf 35737953443865)) (lf 16175145129) (lf 3260741)) (node (node (lf 10537361555) (lf 138550948364346) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601568) (lf 11408850980) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 13577380161132323242064) (lf 3416479)) (node (node (lf 417827) (lf 107758515421196) (lf 417827) (lf 417827)) (node (lf 100949364644900102929432590) (lf 111063023042616) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16980599019) (lf 864793393975787578))) (node (node (node (lf 11208417415) (lf 12214255640) (lf 11208417415) (lf 11208417415)) (node (lf 15839232173) (lf 101164197019656) (lf 15839232173) (lf 15839232173)) (lf 1892547) (lf 3424537)) (node (node (lf 87970662170760) (lf 7084369471799921393704) (lf 87970662170760) (lf 87970662170760)) (node (lf 138001394393267) (lf 15838576652) (lf 138001394393267) (lf 138001394393267)) (lf 16846250187) (lf 3244369)) (node (node (lf 85835946946058649289785356) (lf 983124) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 16375513124) (lf 1728707) (lf 1728707)) (lf 7718199347) (lf 837759150552727568)) (node (node (lf 96218610196615) (lf 12819333180) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438020455122562727954) (lf 111063828348996) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 114852675792889672121417788) (lf 1135020366734786638))) (node (node (node (lf 1138699) (lf 138546787287064) (lf 1138699) (lf 1138699)) (node (lf 133602945163411) (lf 8117396129536604045320) (lf 133602945163411) (lf 133602945163411)) (lf 7852564517) (lf 3260709)) (node (node (lf 7748434236364146507923) (lf 131952938975276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738221912093) (lf 9932406804) (lf 35738221912093) (lf 35738221912093)) (lf 15906726061) (lf 3318163)) (node (node (lf 778273) (lf 9298086860234290741312) (lf 778273) (lf 778273)) (node (lf 15637995717) (lf 1098993765584617508) (lf 15637995717) (lf 15637995717)) (lf 138554908754148) (lf 837759151358033948)) (node (node (lf 57728185999399) (lf 891820484734795844) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327135043605) (lf 14093533264) (lf 64327135043605) (lf 64327135043605)) (lf 1056863) (lf 7084252365015470014480))))) (node (node (node (node (node (lf 90119) (lf 7084306408210998558736) (lf 90119) (lf 90119)) (node (lf 57728185999369) (lf 108864469598278) (lf 57728185999369) (lf 57728185999369)) (node (lf 51133398278219) (lf 120960372670546) (lf 51133398278219) (lf 51133398278219)) (lf 2105591)) (node (node (lf 5033287691) (lf 756690507358601244) (lf 5033287691) (lf 5033287691)) (node (lf 1089973376418857106) (lf 9002893888271801679880) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 15906676933) (lf 3326251)) (node (node (lf 10182981044251920580612) (lf 7084387488397454164012) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115557187741) (lf 107762072190996) (lf 106115557187741) (lf 106115557187741)) (lf 16175177901) (lf 3178857)) (node (node (lf 1319067) (lf 113255469711438) (lf 1319067) (lf 1319067)) (node (lf 1613961) (lf 103365233573926) (lf 1613961) (lf 1613961)) (lf 16913440996) (lf 1134996726765027356))) (node (node (node (lf 7158066364012550996100) (lf 864770298930003984) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218878664843) (lf 74772159496200) (lf 96218878664843) (lf 96218878664843)) (node (lf 1810651) (lf 1044936275599687736) (lf 1810651) (lf 1810651)) (lf 2105597)) (node (node (lf 9887652997286160605188) (lf 138548935098396) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 9076653869361651925158) (lf 882786895388639244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9076870068535266164902) (lf 3350935)) (node (node (lf 18143619751945) (lf 1135001672419835948) (lf 18143619751945) (lf 18143619751945)) (node (lf 516155) (lf 8117450179329202356244) (lf 516155) (lf 516155)) (lf 16175194287) (lf 3375481)) (node (node (lf 4362346513) (lf 860280996443275272) (lf 4362346513) (lf 4362346513)) (node (lf 15906611403) (lf 6936804527508742930474) (lf 15906611403) (lf 15906611403)) (lf 113643749955258445950943288) (lf 1335380))) (node (node (node (lf 1006706695) (lf 92364614205464) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723179) (lf 882780298319003656) (lf 59927477723179) (lf 59927477723179)) (lf 876647) (lf 3326221)) (node (node (lf 13892968591) (lf 774711502937882664) (lf 13892968591) (lf 13892968591)) (node (lf 12886417590) (lf 1098971775351734284) (lf 12886417590) (lf 12886417590)) (lf 7315742763) (lf 3227975)) (node (node (lf 14698111123) (lf 131954281152576) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231151800) (lf 11945787428) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1153054011731837160) (lf 3383707)) (node (node (lf 10773096719422698307588) (lf 516132) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 113813011087502) (lf 129754720993336) (lf 113813011087502) (lf 113813011087502)) (lf 16846250203) (lf 1135009371618508858))) (node (node (node (lf 13745036271623) (lf 704536) (lf 13745036271623) (lf 13745036271623)) (node (lf 131403384971431) (lf 9127460872) (lf 131403384971431) (lf 131403384971431)) (lf 1990819) (lf 3391773)) (node (node (lf 5570256915) (lf 927833887852838952) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150620029098) (lf 1044936275599491084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 68727060930661) (lf 3408215)) (node (node (lf 103914654638229) (lf 16912449622) (lf 103914654638229) (lf 103914654638229)) (node (lf 11953940565910645915652) (lf 945857082320945188) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16577880275) (lf 89619862323216)) (node (node (lf 127005875364007) (lf 13557555274) (lf 127005875364007) (lf 127005875364007)) (node (lf 1089990970752647314) (lf 129755526299716) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 141304224653501) (lf 1135039058432458864)))) (node (node (node (node (lf 1106053) (lf 9297915697060171284496) (lf 1106053) (lf 1106053)) (node (lf 128105521160329) (lf 120959097602128) (lf 128105521160329) (lf 128105521160329)) (node (lf 104576584825608357357895706) (lf 129757136912476) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056431)) (node (node (lf 11476787339) (lf 774704903452196892) (lf 11476787339) (lf 11476787339)) (node (lf 65424633159703) (lf 7748542312855034740744) (lf 65424633159703) (lf 65424633159703)) (lf 7047274567) (lf 3457327)) (node (node (lf 10470203538) (lf 864785692092792876) (lf 10470203538) (lf 10470203538)) (node (lf 139100906021021) (lf 120956211920916) (lf 139100906021021) (lf 139100906021021)) (lf 9298240007368016167084) (lf 3178861)) (node (node (lf 1269911) (lf 1080977167783477326) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 129753513033766) (lf 1663051) (lf 1663051)) (lf 8121147479) (lf 837764099630121004))) (node (node (node (lf 2483101701) (lf 981863889644453904) (lf 2483101701) (lf 2483101701)) (node (lf 102816082649227) (lf 81372987424776) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832853149) (lf 9002893916859104002108) (lf 14832853149) (lf 14832853149)) (lf 2105537)) (node (node (lf 5301739535) (lf 864776895999770652) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 294924) (lf 1515577) (lf 1515577)) (lf 13282196222757368004648) (lf 3473729)) (node (node (lf 10330428900450345598984) (lf 105565330604086) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564859) (lf 1062930883168305172) (lf 1564859) (lf 1564859)) (lf 16040911023) (lf 3506553)) (node (node (lf 12953329809) (lf 891787499385962504) (lf 12953329809) (lf 12953329809)) (node (lf 15839346884) (lf 101167015591986) (lf 15839346884) (lf 15839346884)) (lf 13872528070710125199416) (lf 14631067738))) (node (node (node (lf 4764917767) (lf 819749693805658136) (lf 4764917767) (lf 4764917767)) (node (lf 59926403915789) (lf 945830694041714696) (lf 59926403915789) (lf 59926403915789)) (lf 1892581) (lf 3522833)) (node (node (lf 44531361882121) (lf 113260972589096) (lf 44531361882121) (lf 44531361882121)) (node (lf 1531963) (lf 13153894412) (lf 1531963) (lf 1531963)) (lf 7181262891) (lf 3244363)) (node (node (lf 1286173) (lf 13825130574) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 13288128548) (lf 565315) (lf 565315)) (lf 140753663525096) (lf 3539327)) (node (node (lf 10773348923200854310916) (lf 12819185706) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62127843434513) (lf 111063291478076) (lf 62127843434513) (lf 62127843434513)) (lf 2072701) (lf 105564055994432))) (node (node (node (lf 9740061028098481635332) (lf 16912449560) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1071961176664260750) (lf 129751499767816) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 7852597349) (lf 3359007)) (node (node (lf 12013707411) (lf 1134999473396580392) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 945863679390810124) (lf 1548349) (lf 1548349)) (lf 13429788193594314407980) (lf 3539287)) (node (node (lf 846764701413228692) (lf 138554572243056) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12027736550504854511682) (lf 945863679390810148) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16309182643) (lf 1335320)) (node (node (lf 8486322021408760414342) (lf 778320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132995624981) (lf 129755660517446) (lf 51132995624981) (lf 51132995624981)) (lf 139104127525053) (lf 864770297587499024)))) (node (node (node (node (lf 1597573) (lf 105562780467216) (lf 1597573) (lf 1597573)) (node (lf 1044936279962468488) (lf 666607512983797768) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1126020867820175514) (lf 134156257230956) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2105473)) (node (node (lf 909820593553129611) (lf 102265050841116) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 101717107957911) (lf 1044909887320621064) (lf 101717107957911) (lf 101717107957911)) (lf 16040927463) (lf 3359031)) (node (node (lf 1237015) (lf 9298023798844391161900) (lf 1237015) (lf 1237015)) (node (lf 139100905906333) (lf 6936804515414115024916) (lf 139100905906333) (lf 139100905906333)) (lf 7584211023) (lf 3375473)) (node (node (lf 1564815) (lf 119852807929940) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 9002857875967457067046) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577781943) (lf 981879287706239020))) (node (node (node (lf 4630618117) (lf 774704900767711256) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 666607517010395144) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 778331) (lf 9003002007648207601732) (lf 778331) (lf 778331)) (lf 3227907)) (node (node (lf 9731956875) (lf 1134992876326518812) (lf 9731956875) (lf 9731956875)) (node (lf 31339772715033) (lf 115454224138252) (lf 31339772715033) (lf 31339772715033)) (lf 15638257833) (lf 3178821)) (node (node (lf 6107144219) (lf 105565599039546) (lf 6107144219) (lf 6107144219)) (node (lf 11806208975238779568160) (lf 9003001981259928535060) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 62129856946281) (lf 3219847)) (node (node (lf 303139) (lf 105014769303564) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 103366441533496) (lf 1695823) (lf 1695823)) (lf 8255135803) (lf 837769597188259894))) (node (node (node (lf 11208302727) (lf 94566053412888) (lf 11208302727) (lf 11208302727)) (node (lf 12617883818) (lf 91268592222216) (lf 12617883818) (lf 12617883818)) (lf 1876131) (lf 3326229)) (node (node (lf 87970662170760) (lf 131952670539816) (lf 87970662170760) (lf 87970662170760)) (node (lf 94905178124558541550600218) (lf 14093533196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15906726059) (lf 3539279)) (node (node (lf 51129237020685) (lf 704596) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 14764703780) (lf 1614019) (lf 1614019)) (lf 7852679251) (lf 774708755769425936)) (node (node (lf 56628540137479) (lf 12348547128) (lf 56628540137479) (lf 56628540137479)) (node (lf 184725470322704) (lf 127555966140476) (lf 184725470322704) (lf 184725470322704)) (lf 68727329366077) (lf 981897979403911246))) (node (node (node (lf 11342520453) (lf 1135012667535654936) (lf 11342520453) (lf 11342520453)) (node (lf 11289920815357025861650) (lf 7453313342881852227592) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7315693637) (lf 3178789)) (node (node (lf 12013756563) (lf 105564659515436) (lf 12013756563) (lf 12013756563)) (node (lf 33539064438813) (lf 990907372917112844) (lf 33539064438813) (lf 33539064438813)) (lf 16175177963) (lf 3539291)) (node (node (lf 990895282651873428) (lf 9298023806540972556346) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13893165191) (lf 1098986069003108388) (lf 13893165191) (lf 13893165191)) (lf 13724936103172250681444) (lf 10940022812)) (node (node (lf 22542605918217) (lf 15838576735) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327672045637) (lf 127556905664586) (lf 64327672045637) (lf 64327672045637)) (lf 9335178535360133824700) (lf 1134986279256260624)))) (node (node (node (node (lf 1597575) (lf 131951059927056) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 828737101985054728) (lf 32438747504683) (lf 32438747504683)) (node (lf 51133398294557) (lf 8707709980683172020280) (lf 51133398294557) (lf 51133398294557)) (lf 8658034801)) (node (node (lf 9887580933094851559428) (lf 10469687324) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 100617327796375) (lf 8560280116893024223240) (lf 100617327796375) (lf 100617327796375)) (lf 16040911015) (lf 3359035)) (node (node (lf 12282159251) (lf 94566053740588) (lf 12282159251) (lf 12282159251)) (node (lf 9298023808194401632412) (lf 8117396136133673811988) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 110620845065368920025317422) (lf 3195253)) (node (node (lf 2214830097) (lf 1135026961187029078) (lf 2214830097) (lf 2214830097)) (node (lf 14698504331) (lf 11409162282) (lf 14698504331) (lf 14698504331)) (lf 70926621122665) (lf 12483584058))) (node (node (node (lf 10000343173) (lf 774711497837576216) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898341) (lf 9127100424) (lf 33538124898341) (lf 33538124898341)) (node (lf 1810593) (lf 1098999263142838352) (lf 1810593) (lf 1810593)) (lf 3293449)) (node (node (lf 11745222795) (lf 6862963506918730334248) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023593) (lf 11408850956) (lf 66524816023593) (lf 66524816023593)) (lf 1080992019110461608) (lf 3293509)) (node (node (lf 10537361547) (lf 113262583201856) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705568800) (lf 882798990016725028) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 13577380161132323209296) (lf 3441021)) (node (node (lf 1368227) (lf 108858027065356) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 12348686392) (lf 131405532717255) (lf 131405532717255)) (lf 16980599003) (lf 927843788759089210))) (node (node (node (lf 13355901063) (lf 12482723864) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 103363220307976) (lf 1433647) (lf 1433647)) (lf 1892515) (lf 3490073)) (node (node (lf 10738606216) (lf 819747499211669544) (lf 10738606216) (lf 10738606216)) (node (lf 103916399583387) (lf 16375513100) (lf 103916399583387) (lf 103916399583387)) (lf 16846250155) (lf 3342673)) (node (node (lf 85837127663781805736280084) (lf 16912449620) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459221260487139394) (lf 828760191729549348) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16577896691) (lf 864780748316999696)) (node (node (lf 127005338443943) (lf 13154902084) (lf 127005338443943) (lf 127005338443943)) (node (lf 133605361344659) (lf 13153992772) (lf 133605361344659) (lf 133605361344659)) (lf 139105067245805) (lf 119857706909780))) (node (node (node (lf 1006739467) (lf 119852807929880) (lf 1006739467) (lf 1006739467)) (node (lf 133603213598867) (lf 8560117987306438590472) (lf 133603213598867) (lf 133603213598867)) (lf 6778560549) (lf 3309861)) (node (node (lf 1220629) (lf 11543707692) (lf 1220629) (lf 1220629)) (node (lf 68723839311917) (lf 882786895388770324) (lf 68723839311917) (lf 68723839311917)) (lf 139104396091621) (lf 3514795)) (node (node (lf 221207) (lf 981890277923520576) (lf 221207) (lf 221207)) (node (lf 13356277897) (lf 1098999263142838308) (lf 13356277897) (lf 13356277897)) (lf 138554908754148) (lf 864780749122306076)) (node (node (lf 57727112241161) (lf 909834883244310596) (lf 57727112241161) (lf 57727112241161)) (node (lf 65426780905495) (lf 14764703824) (lf 65426780905495) (lf 65426780905495)) (lf 1007679) (lf 8855139796094808195088))))))
set_option maxRecDepth 524288 in
private def p19679 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c0422646738e0a1132338c7030899061633981848cdf19c40c246638cea061231bc66f030904ee331813a801b18dc00646318c620032642c1b708ea321216ac32705a90b5e19382d6881b10dc206440188721002201c43908050ef621d83bc87230d4c1c8439586a60e521eec35507b921c61978870869b06cc1a64cf3837e33ca43ac1c110e933a61978ce8996f0d7467b4cab894a32aa112c4cf044931e60d78cb687d315bc1f44c6f869e31ba34bc47918f1161e199869684db0ccc1364233838208ca11bc1c1046d08d60e0823487430d6c1d043e38386161a153c331054d0aae19882aa855b0cc415643e186ba0f82176c32f05d90b9e19782e685cb0cbc17241ef837e07ba0f5c1bf03d507c60df81f08473070411c428183860a02142c1c305090de61ae83e283d306fc0f442a586620a92154c33105510a260e182888507070c141428783860a1a11dc1c104750d661ac837887cf0d741f34347865a0d1a1a4c32d06910d16196834481870d640614cdf8382337a65ac1ab1969324e0e18c9289df06fc2774d11890615fa687c5270a99199e081895c81bb037402c81ec8cbb1cb432e465b92ba0674081842302be199c39e865b026201940358c9b104134360848cc506c9342e22d857e8ddb1bfc37646998e5a1a62684c06b14b9341e2bc8d0586ca1c8e35f87229a07038c4394d0183560d2a061c061094a0de205fc0c3017e009a1b2c34f06c933fe5878bd502aa2b621f2c35d07c933f619980bb0d2d30ce1fa8c3282f704d421c88dd07b61bc437987470e7a1994373815f02f61002336c6b50cd9237609c85b707b61032438c5c105cd2116291852108d11cae396872a908721c446e8845056a210a46ec2c105762372438c2c305720afc4384cfb893612fa67cc057007e01ea61bc0df0d6d25ce59b8c3707e63102471c6070c1a17c2439c34f0076041c662836487cb15bc1f2484990e6212246fcbe9162a0fcc60543e581f60f9243ac35b09c211a2174c32f05d11a1e353868690e721cc15e82b311bd21ce47182b712e521264398849056221d267bc0f107cd33d600d807a99e7015c0f74cf18946127c30a4275837a09d2677c251155d33b61ae80f107c933ae1f98c3099d317041744ce786ba0f9231fc6fd0c7d33965f88bfb0772301262cc1bf093607aa345cc590d15338e056826485d70cbc1754ce1828205d266fc4e1012a08e266ec1a901b509c6199827099b709b466cc52f0a5611a21b0c34f06c10d36317834c99af11c41b24cd594ba033c565492f99aa335c49782c11269335e15982bb12913356436885d056a2182669c61b0bb5334619785610aca0bb2342c353099e1a141124ccf806e0d9a666c32f0ac21594173422583760234112436788ee0d9a35fc6fd0d7d195637e8654999712142f5857e999317b42c04cc7869e055c6378c91198b1b0432bc6a70cad330e0d68605198310cc2204aa195420fec1f78a9c95432a641fa8aa08b9b116422d85cc98a312946284cbf865a18bc0d98348997b18bc2204cbb8c5e06cc1a54cb98a320cac0568262996f02ec06d4cb5862a18a41a54cb38c3a0cea658c1af069531fe1a7847706c51a4e0408c7e81bf1cd434940d981be062c06c43e981f60fa231ec63d0d7132be0188362995b0d6402d80c706f132ae14a8c509953009c62a827d0551329e3a3868a994b06340cb80d68b7b16f42dd846899472d4c5c581f714cd328626c853283db06fc0f64c51837e314264fc32d0699327624184be993706bc06f4c99826e103a2fcc0c70bf1325e19785c90a42185264ac1b30699324e2b780fb050905e62af858282ef05dc0c3817898f7113463d84f099230ff40718108991f11cc0e6445d8122117c22e8459047605140134c8d8396322e0368c898cf218f639b863c990f149c2a54c85849a073a641c7110cf5196637287470cb1320610281ca98ff00ac06780a098fb18cc35b4c7b8e1e1cd43804c79836e00d412781ce98ef14ec63ac4c509d931ce16f819898e31aec388c7250e2118e631c87210af51b2e36587350d6d31be23d803b07fa0d9a636c5430a821852635c3f501ca0422634c10918cf19f4329c7150ca531960ab80a698c7046c2c7812f0b5a318632f86ff0e5d317e292854a8d2f149c138454f865204642c882930b5a13ce34b87470e4d04562df8414821f0454009810e89df126c105829b00ba07ba222c4f3088a13ba2a4c5490c12153a62ec4c509e1316e22384ac8c7703b407581988003123c31d80008bf314c41e4426f866609ba1e6c531079917de2fb86050bf11b2637e86c898b31d1c38b46c38e6a1b2a319c6330d851c3636187350e0d18ee36484af0c761c32002c6c50d99000600280010e13123c1b846e3895e18d631a87088d8b18d436246d18d9e1c94371468587261b443424c578d961cd4387426b866609aa368c63b0da11a0e39a86828c971c6c3254c558242047c013434b865a0d2a069c0ad01a5314e2a584810a99314603081ee867b0c9419e458781de0a122c0c58708a61602627cabf049e2e8a626caaf16b6092459e4c4b849e2b7a624c189031e05d200fc1bf003e11740f84c47831606440ba4c45852a0b1a0e5c1b703952a8e02c805d0331285e6228a17005600bc5514a17988a28b401a8a16988b00b401980391431310e123824d1679) (ReplayFast.packedGroup 6 0x40c09646ff8a0e1522334cd2910411996452813105de19944b6862b165e0c8c19681b30dfe110415782c5083621b449a895d033a19a2597cd3f02611996332897105de186c67188ff064613a4452886d033a06cc65e810f19a625740818b2e99c725c430d8665114a0bbc6718949063a068469188211a421ac435586a70daa19ac38a8d2517fe10844b485cb029a2fd420b8953071e347e28b8d1e9a47068430d81b101b602a405d80bd125a254c28c87091a42138c35886ab0d4e1b543358715077634941c783b099c718bc6a0464d867a19340684cd78b8a051413f82ec8e131464690871d0a791996452813105de1d0c410819f0cca25b43158d3d0a0e0c8c19681b30dfe110415782c5083621b449a895d0cd3348c08c81030cd219740964665914a1d0c410819f12e20bbc38483230c5e06cc66b8441084e199443647098e8620841e7895312e2186c452819f05de08f46a186050c1218bc4a4831d059e348435886a90d561a9c3358ca70e2a34945fa8969084216cc38484e30bb92fd61cc814d082d1c264a98709181e2fd41e485f90a721a140548ce29a87186c452819f05de35044a48d210d621aac353866b0e2a3494436810f12ba040c2118b0e9a8304c417781b3193e0c1422082c51276109c436896512ba24d44b481030b2605ea69fc5071a7b12f42a44d3b87420eba3a1cd29026119b633687429a5301e406c4d19827216dc16b4b1f81763372384c38f07321c244b448d980ae07b2333c1b11a35196e24d81ec8263196c31588d905de2c7c21a88a5086234742208821033606cc4a4886d057a346403586ad0cba199c0984b1f9a522c7a692c41b084e25a44ae81370b6610340af83f50bb5338e131892c963f25c44a4861d11b20bbc67188a503420cf443682cd0d620af43358d2508362c7a694c65b0c560bbc0d98441086634a44524cd3884e25a42d98433114a106c27185dd0e8219ac691886c8cb7196c46c82ef0c4e18bc4b8894919c6334a69cc4e30769338e21981ad10da259415e81a502361cb4356865d025e04b4032806b01fe20840b8819101ad334e4b6865b0c5e2524313897105de22940d08d210d621aac353866b0e2a334c58f440f826e10842d9840e963f22944a488d910da0b34087895d057a040c2118b1e99a7106c213896912ba04dc2d9840d02be0fd4669465b8cb610d46714d3792d234c61cc841689e311e41278697190613c2671c65b0862347441088d912da34c44a488a503420bbc69086b10cd621b416682bd19c63492698cd310cb534d605e8d33835e036a698c4311a5f06cc220465b9982196a696c1031615196e45282ef0cb634a41914d2b829a172c20b4d2992e206cc436844119ae0674213866592ba348c4b289690cca1bc468a465b914a23644b6897105de196c4a481a11a421ac4335886d059a0af46928d2788462572692c2ef1786348e213896912ba04dc37bc10302bd196e1778305127604d432d8821033e06cc2208cd710da109c4ae806b12ca25a4081811b0e7a04ac33086f68cb725c40d78c9f055e196c4364d2183421a26311833c886b10d40d684408c9b19343584253867a094c34486ae9a3f02bc1dd453f8e3214fa38ec6b30e39338e035819d19ae06cc4a482bd1a321ab432e8ce29a3b06c42204d1b8862110268cc2bd066d345e32f86b09a2b04dc2d983db0819344e293826e9a0f14c41374cf78a3a0992677c5b30819338e097811b12c9336e0ff8b58869b0cb41a64cc1835a3302343c6870ce5015602980550331335e20d8440998f120425f4cb3830a1c0a657c0d10a7a193c38e4ca98366327a64cc5250795325600c807a992311ec6834c8f890233ea632c5250a891c262d9870891bb033c5574849969a11ec5ae484387e22c1a3a7c507190d1d36293826c8e37149c38d474b8bb611d42ee417b883e05ea3a4c33119511d1e1998cda8e8b00cc632454f8576153a39ec43711b91cee0188cd68d0b02343424737849a33ba39ac32b19c51cce42188488e5b0c946594367869e0d9a392c34f195d1c8601d8cc68d270924349471b8c5a152a384c43719311bfe3158c948dfb0d4438446f5836e323a35ac03b1921071e0db81c6867f0c9419f42638656098a1cbc353072d034e0d380d286df0d441b7437386a20dca149c329052507660dc81d884cb0cac132439386a60e4a148c329052107360db81cc839306dc0e441cf836e073a13bc1bd04ed09ce0de827286770c9419d4339864a0ce219bc325066d0d8e1a7836286bf0d3c1af437186a20dc2207c437081d0eee21d83ba8cc71ad433146b38d6a1aca34ec6b50d39198635a86608c9f1ad432741858dfe0612335c6ff0cd51b5637f86d48d4f1bfc37a464d8dfe193232fc6ff0cbd1a0635386808c8f1a9c32346958d4e1a5237dc6fd0df5191637e86448e331c6c38c46d38e361b4a347c71b0d1d1a2638d86888dd31cb437447158e7a1cea379c73d0de51a8639e86a08ceb1d1c33a46378e8e18da378c7470de11b963a386e48d3f1d1c34f47138e2a1c8237cc7150df104ee392813a8dbb1c9436e46cf8e4a1b3a321c7250c85147e39b851e8db71cdc36d45b98e6a16e2226c735089918c639a86308dc31cd437046038e9e180a382c7490c051c0e3a686028e031d2c30146758e8a180a2dcc7330b71147e389851e889b)) (q (ReplayFast.packedGroup 6 0x26a26e7c4cf07720e4a6cbcd97139137364e480351371372e1dc8370934b26944f9470b8d9e1c2a6d5c48f0959001600283929b2f273411e8233139e09044dc49a5870a277c4e68331066631640f9820d134a365c4e449a5807a00c44d24d9389ae08ea343cd93039519c63648670844b133c343822484670cbc1988333046a36ac1194dc98c7e36fa369c6d30dd5371e630812c9b8b12142f4857c9b8710441f04d859b0a23226e0c3fd1a0536fe025806e9b7b168c06b4dbb88c215fa6dcc081014136de2708095047536d601786f4941f133c1c94a0d8772283c2038a0c9387283c0ab89c29b67033c4f64d4b88e6352c37a4db188fa07326d7c331066636b6252806103e136ae22c801903e136a633b867f0cf61b0c3228711072602841e784ec9b4b11fc01e8da49b4f020c6d14d5d9aba073a1b7c48f06dd36966c981ce9b4719fc32280a49b4319f438985769b3f18642a7415d865e0ccc0ae4d9d8aca0a0a6cdc2f31279366604080a48c87190c33d4d9788fe36560e68d938cfe1afc1b14d918bd216026c7c899112e0bd44534373891e012c1b94d8d8072041c63381cc9b1703c40884d898e2619f26c3c5590af136166c282b1056e21826c2c841056623320f4c3310666015c0f44d838c4619360d3864c9b0300f41af8d2d039535fe0e081bf04d915a62b68568845316d42ee41df84de09c411481df08d1354605a8d50991300bc100847d00de32240e64d7d829a172c20a40b9816e02e40134d1b8c4e346a16ac1350b6a0b526bdc4311af532f60d98cbc9af7189c286830d0be935e62cb82ac86970c441a54d778b2604741494d758236163c2004d738d0219ca6b8c20116b135be23f83649adb29745e28205169135ae15d81190b220a4a6b4cadb049e2d626b3cacb049e2d226b2c58f0b5103d607c80f50331353e19781410331351630285c50b92314c2344d318a62031c1e54d2796962b341208b9a9a330bc410f8d189a4b0e741d64b2f89ae08da216c42d165d34760a08ce89a0f15942c14caf834e32e43118ca70d520cfa618c09b155d1a362db868c8e2f19d438b466f8cde03424b8c4850afd2576298895c92db09ac0ca82ac89bf137c11c49698b66177234ec69d0c05259605f827092bb031c138468d843e32e434682d6873f0e7c0a5841692a7006c085493b873224ea4a4c61b033e13a404d8cae92771814304841703220f2247fc6070c1223fa0b0c66d02c11a36350868c9043076c136826b0c22208247fc1db04e220860ca82aa8f67031c683460b8142191c36045458d820d8a1f4c6350d71035e2a28d2501ae04c60d68d3681af035c6928545026206b421a844112e218bc4a482f519c224ea06bc96d07d220842a281a91a4a04c468e860b02ee311c31d80d70e8700fc08843e99a4a151447f81310f660f3c4a981ad086a330c22089710c2e18bc4a4896512ba069c19e86b10d4e1d0c4b485b307b61074618840d0e7a0fa409982e91275345e68b833e9a4b10cc2a248a5865e353a02ac03f00aa01ea2a2c8a51a8a25246b28545036211043138d2712e121b61cc83ac8a8b35146928d6510422524098886d12da189428185f50bee183c2dd85451647120c2c1486d914a23fc09887b3079e254c3138441030e21b44ae810f12ca040c6988969083e0f6c5918b3305e60fa4674893a9a6316fc6984d65886234964b88d25114a35144a48d278602349c0988bd49a4b22946a289490342351c35587150d6219ac353861d060234926b1c143085605d26b0c45108c2160a6afc33d02c2356633586b091ff356447f4d5d9a5a0d926adcc03049a2d4a47fc8ff0262355a6accd451ab2252421a81ad02622f444b882f5127610cc670474f8c561d3a6acc8a51a8a25240988bd1060225c4098850d04b9355e5e88b5304962b526aac4bd0a4a2fd26a2c131197532c63168cb0827f04d46a2413d827a04fc0134d4585f63512337c64b0cdd1c5e38b853c9aa7087c5cd4d518a3a0eea6a7c5c505d215a62b486149a9b06ac316834a84c714741314d4b895e352631a86789a8f0c0430e833c9a8b16d416b4d378c5611020aec4d7046904c6098892d02b9348630e866897eb18b42a6492d8c563302334c33d0bba18de38a86aa826304c4334815d086606b469084410c5e2524192862712e21824302861712da0bbc1e781a712a61a2435486ab12ba21b44b287150872046c31b88ff063613a45fa89690b6610742ee46378d3e0574177830b127616d469b863705ae02a4056821d04de24b269bc133027234da690c15d1a4210d631384349a8710cc0d68cbc9a43057421981ad088218144b8858112ba2ffc602841d0baa0fdc4b48c0317be050c1d28416965f16fc3a1c1431a6119961c783ba82bb1994333815c8a5709ac138852b04710576332813102ba25b42818d3c82bb2cbc33288a50e8623fc410809b033e0bbc1e789530862350c4a4831910da34842e0895d0d622fd4081866b12d204dc0ae4d438cca34be21886271a5d350623f803d06be0734696c6810d811d0e33287430a0a34f409846678c4e199a691c33b1a2f345c0974cd398aa0aaa3a1c74319a5338e05a83bc99a725b44528665061a24ec09a83131292068417788211a421ab4358865d0cd62cbc436895d12ca040c08d815d019e04aa597c8a510da25740878d2c926b) (q (ReplayFast.packedGroup 6 0x4642c88e7a9d3b222c17988f49d370aa4153812103d93a660ca80da9d2f183c308827b1d2e0ab2364cc810d920dca74bc18f05d93a56268850e9d2706fc0e182a69cb7396c0964e918e72176a747c4391a2a16cc37987049d1b125c25f45298a5a14a2723c6190aea16a2722c6131c8d31866308e188c7b09ec15645b78b6e04e420645fb838206fc72245af8c7a21322d5c5af0bf616aa745c5750bb53a2604782369d0f15d4432466d8b6604dc2ed815f8cda057a691c11b1a453a0e74180d69d0b15d44684e838aea24aa740c8f70582213273fc0e518d139f625c8e7481bb236406e47298e5216a273dcdc70b5139e616c82349cef008400d80c89ceb14042a4411d823a1002739c5ef197939c6451810312b518f631e888a9aef076c1094895912a040c498469d8652164c34e8d769cdf0f6c2004e6d882e104c0a38ce68807163c20147298e2a1ca2735c1db058d39a62148416827704ec0cc4e67891e352a732c591057616b2731c0f703313986630812e892b1c1c34184949cbf00f40e64dd7829e0c8a343c03d0d0d125624a8dd69cbb03dc7284643806a36e432181ca92d304dc0b089689cb705fc0af4e5987fa281a72bc0c3195a09aa691c1a51a4539560a682ec9ca701840f64e4d80ba3932295c1a506761a542d6413b832214ac135400d82760032728c2db050d392630786091c91393e2c881191965393614d81ee9c9700b4523452b85be02442954e49886217c2723c63b021503560ca80d4993f06bc64f463d820623e2053c90101ae15d447c40a38b2216b2001c0a70006028a036c03100da18f43924e45817609aa721c2670a6539062ac80e304ed0fa61f483629c7f239418188849b33038c6ea4285852a0a146cc49a588f22692112c3530449077e66c81de9a8b183c6a2474988ca1d224e6c46f1399064e23681929c7b00dc1b14dcf8056373a6c0c47f1b0138ee6b48c128e13188c3844e23892e388a4e1c035138538e601c81cc832f11b40cb4c5d88ee317263bc46d18ed345620f8d149c6f18b464f4e1f8242387a640c02f1901288601e8a2085ab0bec16a4d7b8b8235ea6a3c1a11a8d358e0d68d62999f0d3c6674c99817a326271ac1870322036a719c31b1c630c8c0a082ec9c5f11c43924e2d88f60d9204ec353010602743184e2b873a03041e34e29892e126430a434b83560d2a215c42b0261389e308860f0ae22112712c18f031205c226cc4d90741388e268848108d1388602d81989c3f07841554d71840e35c270ec0e318d1076624881d89c37007c0fb89a89c33069409647e98342069c0d287e89c2f22644a08e1582062182709c3db083e2cca294c52908d124ee2138399127611040c3818b082e183c1e443bd815e0f3c28b83bc9c23182430785f09c1f06c406d4e0d83560d226eac55904e915fe2b2857e98d300e463481cc936f101c6ea89b69c17372c364c6c90cfd0f8e14a83e29c131adc1b24e0787ea15e2142c01b0509381601d83650d6e037c07182751ad621ca701cd89039936d61028db49b2b00f46ca4e01993e0c8a4fac3eb13e937fe1c383ae9bfb03a413b4dfb877237aa387c3b90e1e1b0c6d74df9807e33d40884c8188e632026fbc4d704711cee1aa83f10e75151632385449beb135c2874df3880e27d26f8c0ef050d37be2d2872b0e0137b60aa889c9bd7014424a83709bd31b3c6d7404d809a18c26f3c16d021d37960a7810e9bc70b0c6314de18c721af2059c09509c20e82058c0b1016618c24e9c3f113a5377e16c831a9bbb010c0884ddb81de04426aec47b10e5098e05a82628a7f188c28b81a7079e0cfc29f86ae8cd303c41bc46578ab2038c1b286b70d821af406f86571ab912b630e85b30cd10fa61f484ac9bb303d46734dd780a207626eac44b07b936a604184c51b51374e12581ce9ba311b40cb8d4903950276033809c9b9f033c0534dcd8b9e11126d7c0831b5d372e247804b06e136be262839283d3123c0f44d99852a07ba6cbc48f095d364e14a8284944300d40178a209adf08ac0a482e49abf00f46b74d5d8e2609dc35a82fb0af53416310833b0d2a16a2641c483141b158c2c14a0b8342357a4fac0e913e9281e23f803d1ab927d62ae83dc93e319fc35f89ed88fe00f41b149e785ea23da4f1c6210b520cfc34ac6b30e6119ce34a867293bb188419f490b8602242a4e9cd050af527462288dba939f0e2c109497585f625d24e6c5a30af1270e12781ca936f020c2038394934f123c02584ad00da0f3c1b849a5839208ce64184ec83d3012c6e5401f939a36bc0f4801f13c507a64d289c9139a07cc1028dd0803f269400f8d971b9a272423981cb0cf218d44f68197891e064e29d84ac803f27d44dc81971ba60e941d48d971b9a27244d28473139a36bc1988333003e06fc0c989a703d2015c02081f303e2072c22c86770cfe1b0c3228233012e009c4e780811b3226dc5038a0b1386133c0788395141a0e4a4dbc081139a36bc4f18dcf13cd08ce6e983a91b2e37344e6832f066608cc12a823b00fa02944f8815b13b9269e6cb8dcd13922694239832f066626a41028db3039619fc3228db90142269c03e8d92934f365c6e689c9134a11cc4e68daf136e27444d389d3009608140678c8c9ba7365c6e689c9134a11cc0e78dcd13922694239867f0d7e0d8c4ef4dd183d2) (ReplayFast.packedGroup 6 0xeaa1e9c4370872265a1afc9a306be1b141e946cd8e4a00dc78246c593f63c1c4f443d3937a27fc77c86cd0d8a1b6c1e989ad07063bfa1afc9a313f611bc4d889b506be1adc319836f13ca27ec4dd846f1dfa033c1c189aa936b268c4f049b1874e278423783f7138200dc1b186b70d7218cc36d836f136a0e0c50449a393ee0e944df86d90c661b0c4d88ef9134526c61c38439140a26c24dfc3871e161b3436289a307a60dec1b789ae93470e1c21c89a306e60dec4df4f0b870e3c2a4dac9c107a626d2785c9bb07a63be44d84a0586e60dec50243d388760f4a784c4d508d10f4e06783d29e0f11bc4dd80371df21b2c1b14f05937e0e0c4d146df8a7610ec1e886df0d0236d2781c44709d53c0636d86cc9dff0dbc4fe43ab887610e41d58399130d3bd621d8ef49df310ec21b8ef884e715641394efd88760f4c35d835e86df10ec21c836e9df7080c71c4ef981060e4277bc15708493bd629d83d09de703c40134de38aba09d2314c629068d137e0d1806b1bc50b8617084de9de315a41414eef8aea035a2b3c56b0ace18525b7c3ed16dd2dee1f88b7a9d87126c0f743d787ae1aee36e86ba8ac315842af861499ef069c3108ec3067d19662e082ec8bb316cc20e85d8816b02d467b412d820604b432c84008a7b145c1e7853c9c3318ac2a64e0f8236163c310833f0d5a1974374872b1c3235d41fa85a88807046c2014b3f8176383a57acaf5167e080c0fe8b389ddb13541d044a1894218521a5c62f06953bae6bf8027017e015c1384c67834e2d12345c1a70679099628c853d0d160992620c41d07b63102082c039039a319c08245ab834e16aa672c57519c936ee2428dbb0a1d3ba65ef8bff07f22c2a771c94111f20bc449c4ec79d8e2f8c60883fd161d39a61fc8be09ca7113c22c850e95eb2f1457a8b4893cf23d44f389009c8b2f8c60383f3161d365629c85d892d3067c181809b12d134b6269850e8a8f183c30285469a3b12d425c85bc8d23098c6a886d50d2114fe4ad8941103214fc4a64ce382ae056c5824c4f84ce2a1a626cadb04822e825a0c4db16812e0623f8b808ffb068c3fe4bad8b7e39a25c6c51d19c5270e23c89c296f312947294b43861e347204ec02b01392cfe5c681f516b12bd60fc8b8495632f1c5dc8acb169211dc5588d2d0d2d2ac61b189ed006e2ac2563cc4d1872313c1208adc956b2ad45d68af504822de2562cb53140e2f7a55cccdf07592ade01f8e44950f015c54348df91be2b145a18245156e0fc455c4ac5849608fc56283f1158d2bbe23f8d9495870fd457748df967e08fc1258ac28017055c084800b013d210e771884311bd3b5e56d81f915753b1e7638b1507ee2c1a763c3fb07f22fa2721cb53180207e45c54bad956a2eb2648c49f03d51c7638e8eca9683127c7214b3b9676297255aced7156a09245a04c8b88e6012c64548c7918220fc16088c6987331341218c4e9853304c612ca6f040a2d6a5a2c6890e3b1c747634a0f811a283a59fcb3f048a2aca484c90f111e0bcc4844b43968a2cfc1f88b429643184c6ec4b1d955e2bf40ab8b5684b3070412c4b1996322c841f88b1c94af080452b4b93940e29825b4c47d182d2cee5c98b3b03fe2da25c9c20503ee2e4a5c0c47708e22e0254ec47308f211fc61c4a87893e07b2542c03119212126424847d08fe2fa251eca3d07fa0fcc6144a3d984a0fd46114a31950a28c451c83f114792a1654283fd07e62a72542ca8707ea2a1276ac1f71da93b9e29d8a6e9dc315642bd4cdb99b629b47708a3e99b73b9c66d8b389dcf08140fb8b8c9dcb29b41018a3e9dc7237c1fa83fd17c13b8610281f914ad3b7e2ab857a9dbb1b2c1c94edb970a29740fb8b489db3300c76bc243173d3b560248c8a9d5f099c7574c8b805e322c0e64ca1877e3282731c1c31cc53b4e01d83fd19213b4623d806c9d8315bc7604ecf807228c2621cb53049e2b52599cc4316653b365ce82431699310e6218ba3047e2d6a599cb9b17b2090c5a545ab8c4216ac19f40f58c2603d41bc4b2796660fc45934ecb8c460cfa764cadb0b462b7a148c59105213b1e311853c9087210c58646438482190a0afc5b5026a057c2ee457f890a15fa758c61309b608ec758808f03311a5621883b48b571a542d54ec58a0e3a8a730c1c104ad359608d8e611ac91bde21186f69d871a546b247fd834a06743fe4e639cc6009a760c0fb07cd3afe06b881705821fb2343c47f0d0d3af641183010ff53aee0c384409053188430f88289bfb15646fe4e518c26184415681991ca2398e30980f381e6398a75cc22b012d0cee311833a9d6f0aa410482ac9d6302447584eb5893a0d62646c02f191914ae310852a9d6700bc64581c69d63136c11d4e1f803a006400781e118aa018a3a4ce1f0e9103560c480d49d47070412d49338b1e24ca0f8c6130c1e18240f8413b8c26099c134813a98e7184c7518e8918e53abe26d823683e333c40f84ead88ce0f9a755c0f102153aa6010810c9d4f09ec1634e9f85763a7a72ac1c103861f3472a87bc9d33062474c4ea5858219aa724c5031c913a8e26d82349d431bb43584dc79b8e16b274fc619033a040c2ba8e9e9cb7220c4b6c10311a113ce0e081bf038625b2051c4f301451cb622d84610a6519ae08181a50602108c39686ad0d6219743358e5a9d3f)))) (q (q (ReplayFast.packedGroup 6 0x28fa3cac259062e070c5a187950f6f02a43cf821f0f151e560df81c1167a2e0c0fc81f717420e2c52c42598152070412c87b91aa61e52346c1390d1913ce5e983eb179508fe55f823f155d096612c84f3196a1eda3dcc1c3038213cc438879e8f6f070c0e084f310e21e7c3d082f10f291d762208189055909663ae84f30a1a09643aec78b0386070427988710eba2eb226fc4a909bd13ce2798bad0f2913ce3da8795047a32ec0e181c105fe0c0c27980870efd1e6e2d885b30b6a3952147c28f03091b3e3678a0e8f0710743c147959cc21e2a3c6c42719791dee00e801500f51d763c5879f05ee1dda3adc1bf19b51d360e08ac68b27196418c44f38f221f4417c87bc87ff10cc62343bd8fbe1e0c3ca87cb0fc6026c4ce411d834e26b2054c79b1afe1824660879b1afe06fc0e0826b03161824220879b0bf635fc0df895d03821d3413580a90316184427981c30322183c17685110836346c21383ff077a1da43ad875d0eca1d8408e876287ff1f743dc87d30faa1efc08e87d6877b1eb41de877b0efa1e143c1811d0f0d0ef61de87c30f6e1f043e287c70652164c30d8e8e877b1e3427183bd0f761f943f3811d0fc10ef63da8229826a0c9c0cf843b0b6a186c11487410e721b540c2867507fe0ef23c6c1c1158e3a8c3cb87990f1a1e5408ec593023930e61608e0e975b07046934bab89c63a8a5cbc1c303820c344384a9d8b7e17ca2c2c46708ae1612541cb9716da07dc5414465829a119213cc27905d9260e23f8ed492f7126c1068cf28f5711fc2388b588c17182c67f477985f6252a232c1c30382172c176445592be0c0444e44018ce621fa1aec09b043e2afa1adc98312f50d5e30785f282ff0f6c200817f19dd0cee30685f2802f0d5c00b8778823b04740c1833a86af10cc1ad40178f56119422a8a9d0afa0d5c1ae8843029e005a5d2c2c1034a3b2a08ec3db0239090e5cc8b4904862f1a5c0cb991692090456549ad8a2e26b25bac30113392dce5a48687177128f612e825b060a08ea50ac5b30c3a176a505c09b14151b2e23f8e5e85cb0ee471e86cb1b5d021e0a082e4809b021c0264113836e11e42628d73039d009651e8a14802f009400b8112968b11dc12484ed18e21c9258cc4e318712bc614e81ee953b10c41ad4a578c3e12ac26f435b86ae0d6c1d6422985f608a21e6c5250789031e06383cc8de316cc68a86190aea1bc4748456b8ad60f8251ec3011b1d28566cd8d8e9427095419146bb8d760f52508c56707cd28260a48eb8940b024c1d04a0389a2134c30a4a018a1613f423449ff99b211a426b826e93fb39c443549fb85c20d0c30a45ed8bda0ed24fbc021022127a654e8b8116ea11b45b949e588660c8a4ddc4d71375278612a8b2e939711ec6e049c5806e2706238849107d126fe312854c8b5b158c2d649bd8c0e18442a649bb9bee08d40478270936b00ec1fc8d0c8da7149475a43bb8b1e046c1e78517015e0eec36984008e6f1cdc5ad824b15b926c660b8adf04922e9238ec5c905d91c660f78c5900b209ba357cdc90cfd1996159871c83af092c50341b981be06e42ac80e3089a18c40eb8dd48a7b1ac436a83cf0a2e02bc33286af0e3214f427183b0935f043c76349ad879e2d124d5c47d1ba5268e01f8ef2933f0ca408c8662933b187409b84211415265e2ca8993859a0aaa1a3c62d068d264620d8cbc931f394c663498d8c5a327a4c3cc9118b215324c1c1f503ee29724bdca5717090eae23c83aa917328f458c48b59d0a236a43fc0e91bc521e63088a8705551cf60d28e0e8dbf0eb477683b481f303e4756813c8a8b00dc2a28002875700d412783aa8dbb116422884be8b8f0ee42e3445f88be115c25f416f827a05ba36ccecd17562dd41208af0814b00cc0aa80a48d9b11e411989c28c17338c5528159159918060dd80810c6117f630587248b8f3b744f645a988fa380c76f435f81ca0fd42ab83dc8677107439e41838de61b9a0bec8450a9905ce21d81730b8e10dc21c898c82e7171c1af85730c0210ec0be81830bfa10e42138cbd130e25ec4c8887905821b3473d85a9116a03fc39881ad0856050c0b986b3131e0bbc19d414b885204520a3c14b028d1b360818e7a82c305842ed46c58c4a15f21a2c1af068918de31b833c8b8f10dc21c893b12c1170e0a685cb05d116b61ad84851e11051e0a38026875736a434b435f886e10e44b0835f13f616b449d843b08720eaa2d6c62708523aec5d643d38b86171c234435f887610e41e9839913221b141af85ad14260f4c1cc8439087632f44bd89fb0db2261a2d6c3d3073210e421d86c5197a25ec1af89fb13220e144c388790d9a16b236cc43908760fec43c85ad858216b2366c3fd07f628021e9c6c507a516b6300817d030617f46e340bd817a0f2a1e9c439086e32f44c1835f13f626741e98437087218040c185fd0aea267c21a887f1172040c1608c610b591b164fd84370872109c2188997133e15d44ce43ab930e26442ba899286df0044754435f86de27ec1af83ab13c10dbe1bd89fb06be0eac29d843b06de1b144fe436f86be14ec21d838707a21b64319836f135e1b7c4e546c586de1b1c36e83d0875711bc77a86d90db618cc35c836f0d9a31fa1afc9fb13460d7c50183ab07ee0ff41f88a15138a2844078837908220eba1d5c3d3084e) (ReplayFast.packedGroup 6 0x1cca00ec47f007a274a00ac0a90f6a1d6401181f3003a06fc00a87ad01ae01ec3b7861909be336a054c02301521e543bb40a981f2008c05487590ea209640e181b5037e07043c5874d1862026c1ae85eb038a2afc55d8ac915be08840e981d50ab219cc13940238eb2034c01182590382045c3c587b5024a1e8418483150f6e1ddc04d8abe824b049431080d6824b0cd43c5825905de070c0e0868b0d521a7c09287770632196409981871416106c3138440824b1e2c0548259061e1e7c68c842d0f5d045e06987b501f3143475140d38eb21e2407c8d3f024a03e4011823d015202b41db825905de1ec43d085190c36069c34486b10d521acc3538ca719721cd40b0830b0f3e16d40cd80a90656070c0df8437027219d40c280d30b12045c156879c82c3173c12c831d0eee0b3c2328685081e1eba092c0f90f1202a4056825906220c1409281730f621ddc3cf85190c36067c22f40f98f12008c12c82ef015203e40928161060e1ec43c5879f0d1a066e49d87ae82c304942e782590f621e2c19087770c3613a423289690f5d03e60cd853500460edc12c82ef125a24ec0b087910eea1e5c0d3861d067a2dd421085b30d621aac69086a70e2a103c3a580f882c324ec496825905de087c3cd877f0f9a067c04d813708421f3c30c81610aea1f2a10fc2590b9e0c7c17781c30382069c30e833d0d561c5410f8785044a282c13181330b620bb2131cb190bb908962e7825905de108c1de421f834e187412c82ef043e12b44b48782843f070458c419b8b9e115c23181c10a1e2b1c3c541259aaa008a07ccdaf18ae31d2069c28f0c05008e3ac80d304b2070c01181c1002a03e43d8892d0ede042c3bb87a70206049469f832309260c62092c77b024a1e2207cc0d304b20bbc3d88cbd1a5e24b420d84270f6a1ddc3d380d70f5a1bc43d740d381a603e410f87690862346c3a98cbd03361d9c3b082250ebd087e3b08767043e1d7c3a981a5044b0b047078762843f09641778cbd083610cc21387610eaa1d943b386f10ec503e612c82ef079e087c3ee861b01f21f2465e8433084e1f4c3c087d70fb61dcc0818575033e19b207cc1a70ee61f6c07c87d2843f10c468d8773197a066c3ed87d30f9203e661c87d481a7098c10f80a90eb2034c112851904b20bbc07c877f0f0e319c27184e91d461dd207cc21f0b0a06b4011801d002a10cc08881710f6a1e9c0a180f90f5a3bbc62087ae84c708946a18776843f02a43ac80d3044a096417784670046098c18a831306121e043ba877d0d1a087c3c286910b7e10a41c78ce70825098e054875901a6089428c825905de070413187810f920c5c6338b190f25098e054875901a6089428c825905de10d43bf862318ce1a2c27186b10daa347c1c78431076108963ac830d01a608941318337033e02a4056843b01a2192465387b7197110ee04d8d2f0f210cde05480ad029e096417783350c461a2c18f864d0f2610c429e426384b20c3418980d30f4202a428c825905de098a186c0d3044a0c343d187b50876067c05480ad0a32186c19b879f08bf16d409a834d058a1dbc06b87bf0f390cde29a878908be007400a807b0eb50c36112814f063a0962131cbab18cd08960a780d304c60c3419b8b9704490cde13181c303820cdc3cc84938cb2061c68d433781a6098c18680a9015a0964177809b1b061ed412c83090f410c3612c82ef015207043b4830d06121d5c3af8b190e11098e3ac85cf029e02a40698519015a25243c5822584b20c1411287a2824b01ac51740d38f6229640e08263092607cc069823d0a0a2e7c5a98c03098e2692069c25905de02a419581c30382140c55a87570eea1e4c056819f087634bc2188d1b0f220ec40c3876b071e19646a8878f0dae04d4359864f0cc60cdc09280d289271dec3c481bf1945098e52c8b42844b02a428e843b0eee067c3da825905de0cac191831d0f4208f416784650c3a351c3d786b10d521aac2d98421095a1a9c36a8ca70cea1c542ed8475081e2e3413184930aa608925a1c7770f6a008c00a810b0ede161406b87a70aea040c5984a59925a1ec2507c4810a1d27fe02f8e2092d310844b4414d829a172c6be83e505d1193604d864c827b04f40b84671812a138411b44b3818a009a258c67106e10f7607283dc8943018c01344438966110c258449d893a128200bc01713fd280600b8a0092cb005c4b240f9802e03e24d1c01713450f4e00b83d2828f005c0a3416f802e05ba0bec01702f927be00b8eea827b005c09e49ad802e334a4d5c0171a39267600b8e6290e3005c70f4529802e14a2422c0171c4d1f9e00b8e228173005c05c41df802e077a3f2c01719b11f8e00b8d448fc3005c4224747802e1d1a2dec0170b791f7e00b8c54804f005c0134469802e11a2222c5d508891f465d081f917051f1e165873317010d6e1ad83ae882b105436f47bd8c1e1532172c47705c9009619a8024827704ec3de474988ce1d2213cc14504f11f1670d89c88f8700d44d547c188e63bea0b9c17313dd02fe00b825f015202fa3dfc3291c9d002e019800a82bf0bec0af466d884219b237bc19d0ded1ef626d8c728a570b0429547498b2a1d2234ec4390d391eee2b18dd8844b06ec11247b9840a322a34ac5030d2910be3d98e5686b70ed421783a083f70d6c59c8b4903f6)) (q (ReplayFast.packedGroup 6 0xcfe750833e8f5f0bec48347ad8ac22c8a3d3c2f312151e8e180888a8857046c215466b8cd6247a3d0c625137e140c32fc60f0be910ae376865f1aea0f6c489842b111a067449a479f90b20bd4428479b91220c0449246218f360694310833f0d5a1974097811b124622444928ea512351886310861d124d1e7608d8d168f37216418088368f2329146d28a808673188419c466b922a215c449866b124d164e2c983228f1f1e3c48a82bd10ad1e3e15f82c310a50ace460883f056622f23b0c1d103d6196600f8cf082270d4c08943d597362f445c38bcd000a2f3a05dc0d90f220f543b080bb047e135c6588259047a38d432c84810a86150425a84690f3622943c146599c6a3a641ea8761017608fc26b8cb11a5208f43a989bd0f3619643c182e90f1e1e7416587330efd1e7614a81e70efd1e3e05d8cb11a522bd44c982ca87ab0e2c1ea465187722f3a1eac0bb1c6a32c4694853501961d4c1c1838717ae2f342478bd116962b3401a823f047a2f2c4f6878f07d21ae45c382030db61dfc1ea83b905962f3c14a86508f372c7c7448cdc82ff0fbc0bf479991320bfc45342f785ee22623cbc2f105fa225a07bc3310fbe009c0cc80f7055902ee05d80d8862b0c546b6479391de212c47288eb11da1d6e160873c883318b41648c9e83cf079c06b433799ce10620f3c2c3057e21820a3c027028e0f7c08a41a98a4e2a1a05dc3871d321e4c4de8e751a5201d40d480bb0a4e2a1c4c982ad1a66070c05c827d0fc102ee0d480751d321e4c4de87531a522fd44c982cd037e1d8427b8503047a0aa405d81e7066e0c8c18d875b19b906a63c98d290a6a008c0d48527150e0b243ca41a99a523a643b085030f262fd43e381a9142502ee3b085031a5208f405d88d88f2b2e145e28b490f1e2ee20facb53171607d45df47938716036216fcacf169a09045ce41a98ec208f40d48b1f05bd1e4628187618ec215221ebc3d71c791e3e01e849103f20fa2123cac1048e2b821d0c44f1a15024e049814707411aee35d8c7e8f0b0b0c15e88b0811b30dc43f4005899e02341dc80051bf51e0e3c1878511520be4459478b809601245ca4789866211a42cb85691d351e1e1dc8daf1e020f523b0c23d01b22b1c39b8e991a521d843c386070c5a18944c9820d017702ec66e83228f0f321c2a5820d0c22148473c82ac8ec308f406c8ac712f633f4338876084a31e1c128824517511e1e60f8249174d1e1617882ff11591e0e17e830305ee25da3c0c4bd0435092e5a58aef179508fe693823f0496091459e45858b0a2bf23bfcbb71596092c5a447378e6e2d2c566824f17b1171e26785c68efb2bbc5dc477b88e211b45f3477785521dbc303861118a51dd623c8b688ee70e141d6476f8b2e0aa23b5c4271a751da61d783b5084e02ca118c23105b21d9e2cb82ac88271184209476587fa35723b1c1ab1c6d1d2e24087588b931d2c13c45c585da17142e4476187120eba3afc32f0c2a006e64b801a85bf2cbc16f815d016e06623adc27901711d66501850e8eaf142427d85968eab0e741e447538c0a1ef23a8c09b11451d3610a8dad07191d2e30682dd05591cd673683e0820b11cc08243338b2e1852137c33304da09bc02c8734801f0064007435d86820d7239accf103dd1c7e1fc838e8e130e3c1fe897289a7134c00dc5c508d1003e007801a8dc7118411c45c98b9211a22e5ccd705da172c1f046d7882202ca36ac3f307fa2be235acaa7155a0fc455446b39a6202ca2cbc5970b2a11a2348c4d708d11a362f7832285bf0b7c0488df68bcf178c2f386148d17023c06446898fc637da342c4a315e118063008aea8543074400f85690542280c234401b803627ba339c4770d761c92336c66d05fe0bf445b466d93020c0c45746599c7e0bf417f88888ca30ba466f464f933a0ba2326c27f08d119262f285608c83123c1f4c47107d1180e14a8dac8c03168c57645fd81de009a2eec8190fda040c3fd45b18b7a17c21e9c3d308bd16265ae8c4b182d16165a88b5716aa05fc557455d9886300a12dc3b1012a096a0e3cda3038d14f60718bb28a0b11f471c44df9ace2f1a26ec7110d8d124e422854a88cf36e4300864088cb2b545a98241173d117e26e83a0882f0f4c20b417f81ca055c019817f0ca2042222bc149004d036e06d8e3501fa02e221dc145004d10de71882e6882721d426b83ae802f121c00b430f88460c3a07dc0fb0ade364a13ac3fd007238b435e87130d6e037c07185590826045c6cf8274885b08146a0412580620492209c47f1a05103e1fe8d40877b0ff435a8cc51c590e3e1c783bd166a0fdc59243bd87d60fb4594438f964e2cda1aec32d053a0a6c4fd833d8122066219bc2551cf10c566b88ee4861f1864745430d837e177c2f284fb19e211a20eac46f03aa15e2070c0e102a20422184c44707250c1e2258392841b015c106865a851f1c346fd42779bf60ee46f486c6803b155c00e42738cf218d46d542638aba09da112c453097d08860178d4a843f033c3dc41d58dc61c7a0e9c1551105071622d8582836b093c3434133890a04ca0cdc00f12a505fe36186e1136d058606f887e821700fc085413982ae26d2099c4d70bd609542874125819e17f208bc47d1dc103e625b846881a71d04353873f0dd205fa054c4f70a0211a2011c2af131a) (q (ReplayFast.packedGroup 6 0x27c00780130172210c1e842df90862342159c23d0f9d02e62088378806700cc01d80371549027e1c5809e81431f046fc8b0a813f027c05082af0699028604f83870172300456a8bdf17e62efc238803706c6020c36086470566032c63c8d33014202dc11e855d165e1192159c7c9070e027c0d7cb5317be0cb4397869b15de08f46ab8e4306860b8402b82b281730e1c1d78303013e34cc05b81af18f20e1c1c1842b197a32ec1648de70bde278403a8e991c6a0e1c1c182df037e0a5446c80b901b6172c267442b9a6602dc63c834513c2171a181c387075e027c1818cbb0f920e1c1c1800f0d0a0f146988a8708551a1640188d7079e233a215c9e105bf1dbc16f80048607004c3e4809f001e37e41c383ad070632ec2138d9106f2210c1e885f9078a2a1c4f0830308550f4640c83c9929a0f3c4ad430387921dba04fc38b1bfe0e1c04f40bb95ea361204fc00f059a079c5dc8b4915962ef4209808313da1b0435e86470e260c0c2e780bb0196028404f823d17021dfc0a781330bde0c645e489af05b2045c5d740bb859a079c5a48bb9177e2f144f686b90db61adc361863315962ef404189d900260e0c5dd85c7077237ec1c88b85080a33e462783c50c4e0f44508879b0176239a181c1e7059a0c0c065868483cf079c42088cd0f970b0406b468597722d245658bbd0826020c4f686c10c8e028404f823d1bae1dfa181c38300260b346fc8581075a109c219837910861e8c2e38a130f950bf618182fd129519ae1e383c51a62062c0ca8eb085730ae442e44598bd236ea199c33106650ace3428c4f0c290ac615882b2882700f433543d788b2114420942b7978e2b2c5dc8bbf178a11dc29d83d685630ac448182b710a520c62ae869a8fab31f46f547d398022b6c1d58bf68f9f19c456346d7875e1b5c1da47b78ed60ed2112c45b04491e6e5dc8b0307e62f0217ac8ab116e0bd4457479588a6143a215c42b17c91cbe232869a84e31f941384033959e00cc583469b96a636945ef466b806e2aba310cb4b1b4a2f2a267c427087a173432c40058ede36945ed8bdd17122f7c0028b9c88572e240fc8b4c863f2f045658bbd178605fc58141a9977236945a440bb895620c41e7898a8027004c67a405596f20146252842e80831f3c0b18054801f19343e485350f6e1f4c1c589bd0352003c1d28041165e149c2c38bf5032a264c18f404183521edc00783a5074e0e2c29a8041197a0c7a020c7b7001e0e9c65e87d3071606a43db800f074a0e9c4de85030c9a14d434d8041047e1e3c16687948083264c7128322801f06a41c589bd0f6e1f4c32687c90a6a014459785270b0e003c5fa819500f6264c020831e80a30e1c0d487b70a020e2c32680150a6a02ec18f862d02fa15441c1876f00a20f2616f8da480a306dc5f28bdb17ba2e245ce8bdf08e60d4424783b900a2133c258431f85961f5205dc1a907161edc3e985030a02193400a80bb0c5a2fd40be8e97070624b4190823f07aa222c48082fb11e902ee0d4838b0f6e1f4c28185010c9a005403283c91c3224b43f08e97132e0c7c090823f1d6a1e3c1ea866b121202ec3cd86210856163c48b872f1c8d0f2629283c507920dd40ca899700451a6e3e4803f059a1a6a09ccbc316922b2c5dc8bc5160611cc1fc87cb05b22ebc0718138802f17ec00b430d8a120c32110c20504411e5e1608d2281a71074069404d86a20132332c1a50cc905be12c816e825b067409647478f2e3a721dec03b0779038601980e08adb35fc4b241df8bf6077a06ec5fb0e8d02a62b680dc804702a401180148bf717ec00a482b80ee01cc03c8015004d13fe27f84f50c9a0054234465983a21962114c0af04511f8e19689fa8fbb131c5a246658a321992096c11b02591bc620f86f08a8b11c42a246cd849e1b320d4c38b035238623edcb0317722d2472c8bc88faf17e45bc47d195fa2c041208aa485bf0b7c5778ed704821f423eac7330f290f4e1d383d308291f4e28387b68f9f042c07680548f47079c3d147cd858620aa2e3cb4915962ee45dd8bbf17322ef404085c68f972edc5a48acb03ae2ee23e4c01119291e6e3cd8910819303240cc47c7969a2f9c1278ace8f7b2bf4589824f15491e3e3c788c68f6f0e2c2a4422d804e05160a2822c8edf2d3c5a88b3916a6001459e42dd8aca0b72328cbcd0ca22f42152c76f037e0a923dac6311c111c7e1f7871f18691ec616088848f4723a447082c1108d1e262a0854309361e2234dce93135908b612c822d05d5193632680d888cf03a4233464d87161a6a116c22d0c9a0ba23bcc779126d1e7e6d682148e13024411d46ff92e61c24619838e80473b14011469b8dfe008a347ce8101ad148648087a311ed02ee3cf88528047036403c8023017622ea20cc6250be90b762b180fc8363149c64840dd85ba0a0a011c02301b102d625c84688047037405a802300ea01c429381f3150e148c29086111d3234cc15680b70386009c13e8e7d08d1037674c80b50a4e07cc54386110046265c15681c31cfa1f8205ac0d907163862011c1f3083202d40f98023059607cc25a81b1167e0e2c06e8eda816b07cc20c87b103e602ec42989030596245457a81d118a235ac64c869b121a1a3c05a8b3f11e11ec60f980bb05620cd41658b3f0c56261c57a838b1db50ac615e82b1109d) (ReplayFast.packedGroup 6 0x57e46d888311a2108c420896d01ae200c44188db119618640cf815e80a308541c680510c0509ae3f688150ff6208c74f8818817f02fc135416f835605ba301c2c50f3d115e5ce8d8116790a7628685810539078612a82c708ae07840d6813c853b1ecc37c850d0ef20b341c68255042a030c6d68603094a018414e8a010fae011422b883f835a10cc09e47d79276043c3348cc30ae11ece28586f904aa1eca0d7c25508660e9c18e8cd7017e06ba3d9c7b3071a030c10a80dc8df30b3410a86f90fad1c260d68708907b10cc0bb47d781b21f5c0d6883d107e095a3ebc50d047a0abc06b838d06da0cfc3ca8eef0fad20fe26b8709886605d46708708907b39ac1664837819e2982417cbe117d20fb45f1410b82160e320fac1f500811fde72283ef1cd11fd6018803b14591f765a68be5040a29823ebcb5d1b4a2fa23eac0130b051f3e6758c2c8f9b2d2c5eb8a5f179a382c640429b96ba1a1c5f440c995460a6c06440dd80aa037422d842e8f932abc6c08ace8e5f35bc397457f8afe27443b382c6823b21ec3fb8877023a22023d5c989105e25fc08e899888af142c18e82c7188a07840f18a010b8a335c22b42db831e0b6c15647a196a630041028a668ef3036400a476f96ae30341028a6a8e3f004408887df01de0ab238cca830e31009601287791b1d12ce23d871e88071dbc30a40c1818212ca1abc60906ad0cee303833a867f035c432895b12ae25043fe861f067e100a3cac94b12ce1cf4437477f8fda205c39e881a802300444fb476f8cb214ca3b5ce29198d1cbe3ef82ac8ad716fc2b5471f8102049238ccb6d0d0e30ba256c719095a1c7a393cea108051c7e5b78b768e332dfc5bd8b708dff05dc6708df0877f0eb41df86de895b0fdc1f58b7c88ab250444e895f12b2068422a84ac8dfb0f8439684708df314342c042bf857e20f22d2c0d710c60b0449f44ed8b4a13b236ac8b501ad1ad635a86d515862bca00cc0191bed1b6e06985d8856b035c4a082b5126106d65e38bb9169206d45654685959a2f440678a5e8bf310ec401433d93be2bbc4e4408f811e0cf21f4c4c509e105260a482190d0a05241f443af88621e820a4c4bd0d0a12d42fc834d0a8218ac49685030a0e008c1918148857b0af41d745f9897a17e4342c34d03cd17e6315853518be1da45dc85f9178d19b65dc8b4904861a1a30dc7e10a95171e67388b88b0f299c5a98c01085a2f7a233caa5019e2c2a124cb1316020924552424595962e641228bb687d32cec29a85c707d10526283814915962edc5cc824508cd05264dd88a5032205242c38b2e8bf3297456587dd1731172e75e88168b8f2ee45c289c517890fa61f48ae68b4b31c41b143e9943e2b8c0188abd09222b9c1f48ae28a8b1c9c2d244cf96c22bbc60d44679772276452e8b85177e2b2c5cc834f0ace15a4018804919aa2f042338bae816f02dc5dc423388f208cc0e744718ace0f8215ec471057a1f32238c7ef057e1fd2232cb530d0e2f7a231cb93147d03161e580c50cb5117e5a98a6704022efa21dccd5177d10ae71484688823165c15543af8fd6203416088068737350451f438f89361c62144c597054d09465378a3f049e286a123c251048e2ba2079c0f305110d1e3eb80c2868b13a430d89688607309c53c820516c90bd61a381e685d303cc14342e78a520f12161c2e705d208bc21d42bb88aa250215ccd310dbd0ade230879483eb07d417a8975130108361f78c2a83eb0bd418082f312f106be504802682d719b4490890f0602223a0b2c5e50bbe0cca09cc5311d69042e2fc80c281b705ac0b28198817b14ec60740bb8a762c4a04fc0d7013e035c46482bb108102de6c08b48814b00ec68640a18dfe0e3c1fd871e813f0b0c15c407b890a280c2ef850e80eb18ec0884071960e0fac5864053958e0b6439b4041969636045e54007870e014c003809f15aa2f7c03a80cb18f201c41a28041173e2efc5a9847f0c8607d4101820d180101c603a80531a6602dc003807080eb001c03a8bbf17be2d4c1c58c0113e2028203ac7c9000e014c038c38b035d014e0f38007059a2efa003c3870716001a007c5eb0c51001e007834d000e01c400780531d320e0c69880bd150e21e405d4053800e01c40078383076e34c405e8a8700a501c60f380070196003c04f8bb90f56104c1b186b70d821b84323807b056e02cc202809503822ee40658075074e00fc5e18071004e268c0778bc113ea2eba03dc07b159501d65818bb9178a2b2c1d38bc30272055c66f823d0a89001e007838301b60edc69887c903ce2ee45658bc5177600dc23883630d6e1b0431986470dfa37ac0038b8519f22364581807508b6042c3bf80a5176d042e4f08ccb17021f6a06dc00f03ce2ee45658037178a11c41b186bd0df21f2404f8df900ea2c0c77683a7080a2f0c1fc8ef681730894591407b97322e046dc407583ce2ac2029cbb916922eec5c287d513d9010633883051b6d004e3968560801f0b340078d350706003c6988387059a027c3e48013008232f465d80b91992210c1cd83a7147a19c456388f88083004c196803f021601ec0d5805300820f2c3048d00801f0e1c16482cd065a027c65e8cbb0c5e06cc6648de7001e3a6403a8d33016e0e9c213876b08be136423084630c2a0f8414c80da801f0b3465e8cbb1bce))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6a0c6c83d0352044415b883d09c6106c21383e1108611520a6c14d0862346c1ab862707be10d40c68471021e10fa0a6c1f3056e0534087801119da06b42198cc10c0e312437f8ce1055237dc49784cf1dc6237c4f3414d907a07cc15b84e304ca0eb426a8a0f04fa0aec17b80a1029a0f8213ec0d7099e0bb47408ebf01361802132c0d70836109c22a83e111721ad41768e8101363afa113c4b70dbe0dd41c68209094d074e26a8a0e8353182c763889c822314340d483a9070e0dec1c283a5044e32f411580250222079c0bb81d303ea0f4438c8c20844f06a41d2838506f60e1c1d48cbb0456009410c81d10222009428684e3002a05dc13e822704c909f621d85dd0b962c5a132c0d71d7e0c0c13e85a5015a187c1e782648353142c00281a9000e0c7465f826d83ce17e20d4c1a9000a043c00883ff0866358c66086df0c120f2c116c3830702086a0d4c005035232fc41e826c8353001465f842907160e0400280450422035c0d4892f045910fe421843e8853001465f823d0436084c03b8383085206a606b81f3000a08f400a81e3140206a423287491d7e09f471583cf0b4910fe305889c887b2ee45658b9914ba2f242598bbe885324bc3ed401d803a2d4a136c2cd04d90bde3a3893705ee23da1efc62708522a72134c2691d110f4e22d85951d350c0e18180d6844f079c113892e84db079c136434b800e0c5218ec31519f607ea175c4d305d5089e11388211aee23fc306861109ae12ec19942ab870a0e1c10d42279042076c1138211055601dc3ef430392520b0442d42ed91320b0441c427d928e0b04435426d821e2edc5e48acb16062ee41fe8dec845b084410d843b03a212a441487ed0a9e20520e9cb1b060630740e98ae483eb035c08782bb0e321e540fa84230602385c59b422b878a0f1c304864282df05bc1fd83ed1655009601282cc83e305fc5fe41e1878a0f1c02c81f0804b0014012838501930e1c10a4025800a0dac28683a9019200540f08024843f2b646068b5714d6087c5f641af982a2d745f88a71043e2b7a028ca2f154a2c44584821f15f90096115820b0412001428683a9074a032411e805102ee182c62282bb0b9600942e181af114e1074450422b86f60012114c16f18760fd459641f5913e20e439e8898835f2ffc53580cf15b105d66038b0f07ea30420b7cb31187a0fbc61f40c9859a00141c280050086376c002816f09fa121c1c3821503a2007c087816702c6004400a82c70b2e076c0f180c90fae11a20b7c00507520446021810f022203b40d6817481ef299c5a98beb0d92300205fcc0517fe0fb45fe40518ca21f32002c051000a024e1078006800b014400380510f220824049823d197632f412a83a70009024e028800700a202fc0b7809301ee142c03c80150f22143403b82c70afe25c43ef8e2b0e5902fe0288007047a01443c8816f012602fc0f9846500ee01cc07b850b0c1201e400a850d035e3b1c66083d10c2214b42e6852904aa1be20d7c0730c1e01e400a80111056268c0d780ed0a52105207bc209150d02fe11e80510f22001c0f9809302de01dc0398209074e142c268860f00f2143405f866b04ae14cc396868b08ba10cc21f8b21156e210c0fa822b0c9d02fe11e827c812703dc0288007041202fc010807700e6142c0b78079002a1f94298852f09a20eb404984d907be0f4a0d7c60f0c2215c207bc43f00a2001c10480bf0a1605bc03c80150fca01dc039850d035e0084308825704d203dc163416f845a32f4116834b00a2001c03b807304520c440b742298f2201441d383c50a1a001c116832d0696082403c8cbb04aa0d0c182826d0b02106c271842708e2210c40c894d127224ac4af895b12ae227428e822884fb0954002422d80a201e400a8791000e082428584fd058e165c253850d069601dc039883f00f20054500850b09fa165c03b8073047a1884302843d04fa08b41d6427d84aa0bb418e422d84ae08b404a856d0fbe09f475b462180f2005419984d3004a0c74310434b8e860d2c087474380a2001c03b820909fa142c03c80150f3d15c601f87431b1603bc2b8479f858e165c38f44ad895a1a1c417479797ca36045ac4791870601423bfc3f317bd02fe03b882b044e02fa3aac1c10166009c0608754839315640e4466b8a6209642e641c99b4207222e6c60f0a5a095c11683c70cd60514060407980f2001a15cc5911265014606c80510b9a0ae41a5850d047a095c17782cd03e60abc66085810c2e1a6e06b869b05361c2438c89410f9221944ab80cf0f2d1c6606b8eef0f291c263bf8818857310cc27e82550e12358c11383810571180e65d82cc8b9b180c12a84fd002a0144286848107021c643178305197a0e9c21387910592331c74685cd06651e4611e820b00091c6612a84fd09020b1c1668597041612dc37c8a008c0732ec27e801500a21434240823d07020b1c2c0810f059a165c02281f3041612dc5008603004a1c623c5c9a1079e26523bcc97d079e261238cc7190d0a1e443c58eb31da22daa397c6850bba2c1237cc31d05da0b1a321c18b088100766028bdf003a2ff2176c4d305b609ec176460384f61cba14ecdb70cd5057e067815f147d08b612c8db7012a08b20afcd81106e190a028c29d19360a741a58cbb04aa0c4c182805109c6057c66d80550719) (ReplayFast.packedGroup 6 0x2b631284830bbe13d42a08649085500960128d2c81132f0c5818acb17722ebc3908bc880d3149c74a4067834a163c16089e2801b0b0430f858f0a3202b40d1832b023610e45d28caf0d5a1ac4354865d0dd2061433a812f1aea022420580e705a6019c034800c8303163c2d983db1aea1b9c37486f30e020604677402185020a0c01086e2828b135c01089e1165e070426981448533182432f42098412001a14bc61505323bc20e5c03503950a1e265840907ba1b441cb424b8c9a008a060c191018108a65578a1b040a2b6a0f8c1f1049505be0b7822884d730045a98a670f722faa048c2970122066212ac7af122d083e2f58dba841b0fe4106420b84b20baa0e2c44f0389024604882e30dc60ba20f8c2550a4106ce23d8de0829b1834302807a82171dd45ad846d16b103060ca80fd0181036e4d5854680bf31345ac405b96b235045f2403397d235045ae402381420e0c02d80a1041200140118033090a36ec2f585e50bd2341c65d8583058e157c3ae40338046016c050820903e6001400a8111006610d42f78cbd058e0c644d7810b07a206a2019c05b0142008c0888065000a138c15782b7006632f46f38433084e0f84421895b00be257c06d814d103100ce03b80730412005419182c7198210cc0d686070e3e04f2011c5030b02016c050820f1c32148c3a989bd0c5614d403281f3000a138c1578cc1004615c40d98323058a32f4213803303e2035c02f80db013609aa0f8cad115b6190456741b39976092c12a805e821701dc6988e2b165e20ac3ef85c88143028400281b31b7617942f58459090a016c1578435197a11042c18d07021e0b1c0c3855f0ac61d74674820b071a0db419f8e4505ee13ca050c1b300b6001400a811102160b1c05084350c4e17bc18c8441031207c41c6836d050d08c62f184fb0a120ccc23482311d2d0a1e15789af067d07c610584fb0eae18f418140a18366001402d811102160c8c6608605063605040d684331ca60adc16382af002a0a1c25483810976283c6fa84d50e3a07c417383e5014214fa143c31b06460504198838d13fe0d646928287165e10dc6228214850f076c4ae410b997a18bc2f7810a84db2f7c132cd4116a5042e72982b7065a0b142cc875909020854143838d0e9a042c13387e3073a030a12ac2fd0f31042e3a6810b042906ce02d84bd042a016c25e838d00c20f7a0c7c39b14c106365fd8c11080e302a09dc3f707d6302a02dc13b00b617ac301405b80b604ec0028dba8277001c02d813b022239cc166413b80b604441668341059200140c6860f0c22263c1c682b71ca604ec66d81b3055a063c08f81210272328419b83e705be07c66f383ac8367184c14b8e5d1ca227fc1e18eb48277393409d8054831b016c08882cd06820d0c1648005131e394c0c68cdb09c6110421381f0831b0e345bc8055195a0d720a1ca61019e2b3a02dc503000e016a06dc0d7114e227c45081b31139017e06b88f91202204447d884d11163bbc30c819f1ac9016e3018005002a016c2a084810a8612d416484f70b2e1d7c496832080b70e34166832d0c5a06340d58255137a2fd450185250da6017c02d89ff01b6050c50283ac84ab0b346a6818c83e3035c46d88d311aa23440d9c6191dde163c36d418d859a32f4166832d059200141c6801509ee14041d38597068e06cc65d832105b627fc1ef40058a1a00120afc7e91075047656a8bf3161607c45ff40058b0208f4214826d03e600141558b730536212423282a1031a08b4283825505de138c00a892f1d7e078c500815f1dde0474715874900ee011410d8de70ee60e6433484ac823b04743c5415f88ae1f240af80d6823b168c2ba859d023a14ac3bc882c82bf16742d1879704ca0e2c0af42a1800a0d32143c28707fe0e32136c50d085209b400a825506260a841c58385047a0d341d081e708790a861c58385090213e425a85430a8205241c787890542344c0ca877684db001c136420398022d4c1018bbe84db10a421f831106260c54136443f8a1a0c4c18a843f03ce10ec3fc880f0fd620344038ea5101510fe1a683138a0e10a418980058b02001428383a9197a0092189c3130bd60092002c507000910a62868428885f0dec1e341458042051411d43a18742331a214c5810a0e0442176c2ed01ad0ffe217874c87bf1b4c70c43cb980e0fc460841e18a0e0092037c38d16f20522004c63f001201ba063c0c703c109c62fd8270873f01e406c426989b609a20e1c1c30bf90dd60e0869086af0d442584231838208c2150c1c305410cee289851508990c0e24080f8857734ac2df839f1bed0a1e25b838d094a085213ec855120a09f4479890f0cca247213ec91910260f3c48e4265904e14ac3f8415b97a22b540ad8bfe844f0eb41bd83c483eb2aac57d83f515ed071e01a81c683532d4c5778bde831b273c10841119976044416681e7000e035c21d8708822332ec088414d868a2562088c0150222121c1d4838706f60e140a682c7066206340d484fb06ae0cec31383330b7a078c25341a9855e035c38481f50d0906360d6883d188e18ec6ee414d855604460888015029a0b1c0c684311a3613ec28483570676189c1ef8189066617042dd85bd03c635e41438021044d0636088814d031a043c00881ad0866330430b82af03e633846fb823f13ce)) (q (ReplayFast.packedGroup 6 0x8440fd841102b620041588cd4819302a402883690cce005421a84311a5e05342e085bf0b7a2ccc4458217000e0a0c46188bf1182231417982968153014421a84311a5e189c05485f5074a07f411f8563021e1a3c18f40a98b76025e02883690b0502260ba82bb161a0fb458a4051870a02a421a84311a5e189c68d8187070e01441f2856b0be617c428680450b25014621a8097021e10c40b78d1b030e04541c380510cce0b0c0678088815339244df409786d2199c00a8435086234bc31380a90a1a13ec1d285030882061c0c4818b01921d5c1b5842f06f60e1c08880450bc60c6404b827903761282064c627086202a422081870a1a140c1d284351a5e199c1c382c7021e0a8408880450b26324c18f40a986d2199c00a8435086234bc31385cf0bee17c42d885c10b76078c0548d1b01b60a84163818b06f6032443280f311a1032618c823d0916077c1d88db70191078e1c284310c4e0da433380150b62384447185f11a5e151c1c3837b094e078c166813311a106ee199827f093e2d043f2827b0b8903265e48bc717322eec5d784750ab206ec26380c880a32a8458a805114750b2e6da802f0d5d023e04782e08587177440d881d1c261fea15dc17507de0fec60542ad8bba2c0a14bc41f17a903ce06b895712b6295c40c401f803e03ca03ac01f00e9023e00f808e8527007c15640ad803e02b2146c01f052d024600f80908503007c3b5427f803e100a133c01f08e1098600f87ac829b007c0a64013803e004a12ac01f0bcd08de00f85668463007c2b0422f803e1eea10fc01f0ad1086600f8c6c840f007c31d4199803e066203cc07919f107fe673801f0e5a159a0fec01f061907e63c1888b0f4e095200dc60d0035061601b818483eb07cc00341e59a6219c418840c58a4a34c406241dd850235244e141c983f22bba0e0c86f060220e20dcc043076906c6600848f17d5067623c84731825057e33e8713060503261a88c7a80f701ec3fe815e803f06e40d889d9033a007c0e88331065a032416541b1836227cc0dcc385033906c61978331037227546ce81b08373007c0fe84a9055e06740e88331051a26e41c38219135232946d98804836336f44fc419d86720cf20c2c4c705b5060e0df87e10a4e0f4c0d841658ade0f8a0a8c5a3040e365a09fc1291ab904d641c888300d61fea08ccadd019e300a058c3fd08f6195a042c34f00961ed2023c4750ab200b40c18c6f1da6174c2e886b7008e1ae203fc3fd00760d3c2ac80e302ca333c3b280a50ba6174435b86bd033a054406f87131b3239046c38119027e164435186a50d421a640c28705052601fc26181b8808f0ef44e5819d01be390409a8d990ab2038c0de83fd00760d3c05882d7098e113402381a1091a1efa023c047010a18c2058c5910652046407181bd00760d3c35186a50d421a6439581850e0a381473280b1091a14dc26182610a3d06ce7818192835f07fc4e041a1933e1cc47324183836638b20b2c4750af61c8c667415d99be19c42e186b2801300e42828d8d001219fa0a5c23d05ed04ce0f9831c823b11f40e4410d84b20b0a07ec48502c903e620681831ae9028625d80f880f706740cf81a10fdd0116313815d073e0114306807b0bc60442022c431197a189c21a8045014204cc6fb843506de32f41cf82f70e5d028618c85f2811307d40448b1507de2be2044c3ed07f62aa2028c3ed1471011668d8189086232f4313835d0a1210d40ae839f09ae070402883a501420e3424e8375011214240ae862706ba01441d2838d093a0dd404a8d1b0312061c2188435029610541df83770ad2043c07e80450ea9014668d818b086232f4313835d0a1210d40ae839f09ae0aec1d6842f06f6043411b86fd06de1f5410e811d00a2087c0d785dd1c2e0fec150892b195e256a086c431075a0dec1b58d1b03160aec0c48cbd086a0704117823106f20434013806303ba07941668733063d08c6218835d0576346c0c48187197a189c28484350b9e05740e0810f04fe33a407e82ef0bd60f84238845b0a22099c118821519b60b1c39980d705fe2d2213fc39f05b209fc2c1811086bb10c41cf838500461dcc284815d0c4e10c41c28ab90b8238a41ba8d1b0312061c65e8381086a135c0e08671012a34c420a80898b5a15bc152810f01110d667398cbe869729b40678c0086871214002850e850311cc29d8c5b0d9905de0bb8280832306440c5817086131b0c319804b07720c241b8428999f61b74144433f8f62221a19cc1f3000e1f1210bc385070e085a19bcb5715b2093c607431792960c5c44c432b873e0012189c6130c1218442a0874a85ff2f245e284730b3e166c1678bb71792275c4ed810f1606141470b86770cfa0ce406f87130d52390433a8baf0aaa0b642bd8b9907ea13345e085b9080a3b0217cc62b1a1d0bc617c894b12020bc449e42f98b9e279c17c82ff126d0c461e28269078d0c0e2ab8e0685fb3b0c00c838e85070a0c24d81fa85d711f4017820103990ba66cb8dab1b960dcc1dd8dbe85c7033c4c142df88e608141398c8085b711dc27642d38c9a0e1401142ad82f21852150c86501ae0b044a0429b858e21c41664089925e022209dc82f02760f2a0e5c0351b4e072a142c035005e286a141c1f306950a0611f860b111504be19087630635039e229844f0509) (q (ReplayFast.packedGroup 6 0x4165a9845f1a8102765ef8b531a82281c22f80230ab900761c2801c810b02145fe813f14ce029458583f301ca0fbc5ef8bff09120e146648d0718022b5404c8d5717622d4c3d08c81037a041433b867f0c8a02741d18bf2810b04fc0aa80a516161e841c28381010905560aa80a5161505565fe826517be05540d0c385180105565a98473013239fa09fc38703ea06a2052c26f021d028e1018aef16a5026656a80ff03b605545ff8cc917a102165f5838b17be2ff41f980e514ce00ec5a981b708fe02140528ac501322b5200ecbdf17fa0fcc072838b14ce12a401d80ff180a11ec2ab813f16a606dc00e84510902028c5f58ac51a822a140ef8085047a3b640fb827517a201f411c82d91761028e6028b530aae2f7c1f9838b14ce12a405181f303ee328c6558a8504ea2ec2051cbdf07e609b200ecc0517fa0e2c5338bdf08f604fc5a982af0aae0fcc07284a91a820074542887303e607dc0358ca304ea33ec5d880a30c9a0a54412413f97be2ff41f980e514ce04fc5df419998021afc5ef8e2f14cd05866378c0482b30dec5f5414b9d8e32dc09d40c7818e17a411583a50045031e2f586290bd613ec06385090b05031e002843503ca14242b28ccd02960f1c0ca82a5018e0bdc1ea414b800a07942f285e90a120e946668563086a008c0028159069203240a58bd5176e13cc1504159886a1594011800503120a940ac80c9125e09120acc0230c51047e1cf80230086376c1cf8023090e001408f8d2d1bea36ec098c111197a38ca08fc39f026201a2075c5ef073e140c2f4811081ab043c58140c9821e16bc3478b02811b0bdc58240758b023bbc58a405d976e05645e14029805225ec06a805d00523b0c4bd807509de032203ac49b00ba01d425e81ef00530a7c145802909de06540c481d109522d245d78385177203ac11789ed011a2f02075cbaf16922c0c5e4807984ea035a03ac4ef093601d40cc8c9c80eb01d46478385005213bc0f981e280eb0e2c03a838103ca035401484ef032a062458184a9069a0e145dc853f0f360ff41178bc880eb13bc1c2807503e619b203ac385093600a402e84ef03de3274112811f0b8e0682014c05d046a196c27780290702065468980eb1bba01e403a874f0936017432d84ef032a344c0f782a3037e2ac4344821880eb01f404a8bbd14ba2d245dc8bbb005e11fc1b18aef0d6e0c2422f4029846a01d4277805d01d6377424d81ef053e0a0424084df08a633b42358029051605845b18b6716be02341b14161839e369433b8c1902c2308a140c23509de017424d81ef053e06fc1444075832a062403a423589de06665a481f3070a1df2064c1f3000a03220b1c16302ce0662105c03d0fe900e601d80391c95076e0ed8ad481df03bc6ee41f9849e2d4205ec0bd1819061e5878c11181a2d5c603846f1cfd05f64ad894710d61d6c4b141458dda056a05bcb81016d01a601183a9197a00141468023075232f403483a5090e001400a838509ee18ac69b8e19070e0dec0be81870a46105c0fc8235028a0de47538581108907e6191820b03f22f445eb8bcd17362f3c1408a5e80d3008c243800500d20a441c28e1885230014146cdbb06460442141cd310539072e04d86b4824b11e412781ca8103020423f82410249077610281dc850307a41dc86cf0d8d09fe0878b1484f31534169854a806f00dc018803d143109c61fe8be484df10d42c0425b870a0522121c11b1cdd08c63878c76801311bc10280088197032c002853503e6032c00a8231198e263c24c8497015a09540884231895607cc003834b15b5085e72d8840842319f4225863883fb00bc76741fb8072141433f86550cee1b842d4835f084231aa0f1cbb916922f242078b0283bf2ff45858d5b0efe2b120edc157161506ee32680150fc1068612188f8815b177c2f280ad0501036e06d841882e705cc0d0404782e6011a03fc17300fd06060b98180836b05cc659417b82e61c5a0bcc1731bdd05d60b9866e82df05cc331415b82e61c0a0a6c1730ce9051e1cf8110822b0e7c01140198ec2128c0f7801904dd01c63fb80711c8903d65a98c0117d60b7c53340f3890608c423440c989be10ec5e38a5d169206d423c837d191a012c5dd40c581060c22059c0f51cee0de2051c2910c32028a054c381070a03141c5814880c70b6414640518862018c28680510c4e0da42c18231053211040c48187086a043c16e8a0d022a062c3338d2f00f635ec00a85cf06f60dac0bc838701520a6c12d802681530bbc2c185650ae60aa449780d7057234144a08317126e250c70b817b1289025e06b8841119a019c469406380a20da4218862700c6140c2208187070a0ebc6328a0d0192045405983b080c701441b480631a0e0e1c3338015086a34bc313836b1a360dec0c381890316025c0878d61058e0b3414d82dd0ece076c0138e2b0025018e05480631a36061c064c051086a34bc04b8cd10631018e1c38051015217841b48627052602a406480510bd60da43338015086209a41b58d1b06f6062403181e5076202cc3388095028e09c2064c0c904d23abc5a08095085d032631380510bc219642f58369086208c443a83b0815310c431380a9019217d42e08cdf076103261c3804481530da43338015086a10c46978627015203242fa84fb088208fc1c381891116) (ReplayFast.packedGroup 6 0x296c1208a40802f007c4968016803f007c00b864d00d1005e1cf832b002e007e0288114802f36ec08a8051075232f40f082b71ca6121c74a8df5004a0e9400a808b03e6138c08f8227070a0e1c1bd811106d61cd473682ef01f6053c0d68171032204f40a0801710e2007c04487ab030e063413e87d100be161406f84730a7a31a207dc11500a201a2053c6d5042e2c52045c115075232f416640758b9e01d2038c10f05590176053808a801f0ee41c84005897a0e7c0028dbb086a083c00a845901f6003c1c280fd02021f9c2b1807105422c0c02e889c820312f41cf80051b76179413040fd873e001425e80b51b7503ee1c2811481ef20ec15f883481a304dc06840f5834a1c9c4ee40ef9dce29b2076c45108c2135417340a9897a02a462f862d0599039e25e860281b7160421885ed0c9a005406d405b8a760022019cd4104a5008e24280fd0a1d004607684d5000a039c507838d0022039c00280ed09aa283c1c6800703e60e9c1cc82b70046078c0a580331b7a016a076c00501ce008c08880ed078a18241e3818b19823802076c1110bde08aa073c3a5078e0f140c5860907521102071cc1504e22c4206fc3ed03f5006e302801a813300c40d7403d807a07f2043c0510d29004e009846880af0e1c10687ce808310740c0403f84ae05da013c55b050d0046087838b000a004400381f3007e0e1c06f821300ae0e0c0208015004e021c21a801500ae36ec01f802701da070c1c18d8b01be0e1c088816d086a0d34660831b0c0a10dc0f28414810f026470c4041802a009c10381c31b16043c21a816702d206ac1d684d502ba08fc04382f1125a0d0c09d804081bf0e1c01140d99d922b2a068cd470602356437b40c195a6286c56d8ad115be08a42378dab0e1a07a205fc38b04b502d621a810e815712d405a40a3806e2884523802b1565026629385251ced022e2d7827e810b187431b8a148093186439485da805f0b9c1e385630aca030200ec15f0a090026055802f00120074024813f043608540528165180a02fc5d8402f809207cc1bd81a880132c2c00e8009009207cc5a9808507462fcc0178c050ac637146018ad501320492017cb53027e299c016804903e600741ec89eb08fa141433b86790c6618d41c28c0106f62fac01780d9059502165858b53009207cc5ef80850d9619fc35f816117be01240f986cb0cf61c4400e80090ac637146648d1118062f442e7824d18ba370c5f94085961604fc2c3808501150026051804903e600245ef8ee904c900260048c05003a02762448a0c8013027402481f301462c2c5a985050cf218d433b863308fa2ffc1fd813f14ce00b400e83d913d603445f58385180200bc00480d99cce0dcc6e58dab0aaa154c2cf8d750a2e0512068c37b013b028c5858bff07f60272051cbff0092007409f80ab043608540528165180a2ec42ac802f06f62f7c1fb80a2817f156401740ab870a01240f981a880930124055813f070a0364011845f035102ae0248385106101260248085827e299c6008b531b6a19fc1bd8198809301240428b0b011730045a98473036e04fc3d08a6717d6012c1a8802d003a0f644f58db504d60b2c33b867f0cf2068c08081230c6618fc31a863105d202ac045808302e902be2d18e66810b2d4c02480a5180a02bc0218bdf07ee2ffc6f38d571b4900be09f8a6718022d4c6da86790c6a19fc31f86770c6611cc01781b70f4200741ec89eb17d606c413583511b2e372c6d5844d05d2166c2cf851b098a132c0bd404980922c2c04280a3008602be6c5801c814704fc2c34085810a0e145ef813f020902160248b0b070a2f7c00e8c83180a2d4c6af86c10d0202140518bd103ae2b52051c10f1bce10d408f4085827e299c5ef8031003a300c6428bd11b16379c0dc4049827e299c0518129177e021400e8b53070a2f7c6a08ca3015e3014024813f16a635046518a07003a299c6018d5b008e03ec5d840af893606fc2b18d11193a120c36284ff0c35021609f8a670146049c091801d07b227ac6008b53010a02fc3298beb036236d413582210cee18cc1b98dcb1aea02bc37586ef0c9605bc07080d0817f04fc1bd85868147007409f8a67005a0214329810701c60f945d840858d7a19f409f8a6716a602146da81a0810b357c5ef407d81ce33ea024c24b191d00765fe813f14ce0214602855716a600bc23e8049161603941fa801d0cee19fc33e86e10caa1afc38983dd02123b7c2108bff1c5a2f7c1d483a306f60e146018bf30aba06c4089401d80922c2c5a98085180a04fc282801d0f41012609f8a6716a605546008db502aa30040428c0517fa04fc53386770cfe1afc024873b17bd012637080df00fa2ff40428155009204fc3d08a6716a600bc602855706aa03bc5d8887f1bfa028c5ff80bf1be616a45f985d5074a300a051c0ef17620abc09f87a118022d4c23e81b70752379c6018bd11ab6175c168811d0b3e0dec07b80f506761a7203ec08502aa30046028b5308fa04fc5338bbf01460bac5ef86790c6a05440ac4049827e1e846008a67037a010c6ed8049092230145a9847d005e06dc2ab8355176236d407486770c621a0c06f844d00fa07646fe84c10446097c167823b173d06f609f8c01180a2d4c5338bdf07e210b20aac08517fa30141c28bdf07e2027609f839f0139)))) (q (q (ReplayFast.packedGroup 6 0x18642d984210bb61cfc39c872b029a14dc2d340b18212251c08680b101bd04360848947127e002449d8943128a035c30f858f021a10d4430894b128216cc20e80411dde034c6ca410d9282226449f800901be250c49d894507b6107c06b8137033e163c4308e150236090c07c86ef0bfe19840b780cd0255042643080df009a01bc46681e7059a3422083c6d904920ff44d840b1879e0022022c0010089011e058804680370bec00d40f5858203d2011c001004500460008010816300ec058403d800200f2082c00103a5040600082b680ff11d403f40418c320102078c20505950076564801d15b1025e23c8697042213c2038c0710002002406b80971a8605f407880fb81ae038406d80df01ca031c7778066812f00040048071065636ec0a382b700320c8c087805d197a109c1f0809701c203cc03a80e4812f025c35a83c8812f025c04d83cf113501c60048001002e10d41ac80d702fa01c4078c3cf10c624fc4a780e78eb62532038c0f100e102ee000814680271214009808a81672124059803706c21af43898d410af62d72059c849169a2fa4530857b1b120baa007c3a7068e003a008c01101da03ea054c13b1d8e21b4334408b800236ea01cc039162101ae00080a90a91016602c84bd059a18b4073827918be0d0438d878d016501660738069070a12f41c5803d00b2210c0438865125a022c03580e480b312f416682c90c5a12e40808279037609ec5188087125a0c8411e8462807b12f401e82cd125a12f41c58385029212d4315819b190e07b201ec4b5097a0e2c1c2862d0e3600f40a481eb0cb60164090819b02c6383201ec385076a379c07340398176002200fc20b007a00e200ac015003d025e1cf809681db00540764071873e01c2011c015004500461cf8010805f00540174101802a124a059c39f016501ee1cf807a81fb0e7c09a40fb873e0d0a07bc39f057903ce1cf85dc81e30e7c75f40e9873e1fca072c39f103103861cf882281bf0e7c40b40db873e206a063c39f0fd903061cf880a81730e7c3ff40af873e20ca056c39f103900561cf80148157175c4af40a780ae235a050cdb5013f14ec33d86790e2218d40d9408d888e064a044cc13182a1754606408387462d5a03bcb5916722d6c5a6853b1381011e1fe804680e703dc3c2833e80df0e2c02bc0010a9101360008d3c803f0cac00080a10902007c25f401b8b6a0c3a009c50d073e031c00c84fb000a003c1c6807700e607cc0e285eb04b2177c21a85e90bca000400b84690026157c2b28563021e043465e844105ee02340c4805705520ad4044401980020e7c04140058bd6096400280ac801f001c1c64001802e01bc2a184f70c9a00540558541043e01a428384bd0a0202fc25a8001109208dc1c585030032183400d82fd025e0bd400740198a0e12f42a1854109ee14043268015002e08641998019013e0b3c5d78a5d17722f043928c37009901be0008017014e001c17c806e814f029c000838d000e07cc2838503002e18ac1a68cc1064607c2000c5030c9a00242c083a50001029e00b822c8003020c1bd83cd070e0e1429a80170f020c5406b80010182033c404880b19ca203a041c05106560dac1d480a7197a06b46dd8111010638940c88d4f0635029e1d4832b197a0a32041cddb0105025e40f875111f9020e0288387012e0e9404183850c9a14d400b83150f02200c1bd80090002033c060409786560ea42438df51a5a020c1cf813081070e1400b82ab070e0c542b9834d012d017e1eb835a809f03c40ff404d81d2098a013c3c103ca0c2c141401f8932125c12a8e52803b175408b400f80be0a9a000c38706f629c405383a9000228bc1fd8a6a8003029c50b80af08fa073433b86c300020ea41d2801f0172020c00e8a3b147228dc5198407001d0076041835308fa073433f86550cee1b0c0db801701c2036c53e89b315162a5454c83b901ca31ac00e8027072618c402681530b3a1684264804f0369036e0bf8a6881732a4451a80df151d007e05380af00020ea41d28a65002e298c04183d9142e11f40e6867d0e2619fc32a86770d86007c53e89b314762a5407083b907260e4422584c9099610342bc86a70b3a16840ad401f945e020c50b847d039a19fc37d8157038e387400f8ec1080a109200fc23d14e6007c1dc81e5129902be0538001074a292c52a8083015e0e1452940af8752294451683fb074a292c526801708de290c2d1837b1492123c057870b095d02be24783b9060e0752053c00107520e9400b838506f6029c5218a53149229345258a5514a2168c237848f01060ee425787070d860e4420284070cd2293a053c37b070a00041d483a5002e00d40538a7514fe29f453b8a7901060ee437a86770d860e4420284070cd229ea053c00106f60e141d483a514e200d423e81cd0cee19f43618713014e2a345458a890b46020c6a5844708920e544e6841d0aed029e01a847d039a19dc36180af15262a7c54b808307720e4420284070cd22a6a000c3a5002e289c5158a19143e289423e838514520dec2d18a2307720004057408b821e029a042c301010901a62c08431070a01a400283b481132d846a08c1a807300e457f4069817201a400a84b5011202b419583130a8613dc0794089870a036a034c6670b01017e01482a8804b01441da401f943a) (ReplayFast.packedGroup 6 0x8c159825f0056093c5a78025167100ae5688abb004b12540cb402383f22b4a00cc0090032093c5688abb051e065a00cc009155e2d3c13b8b3880170024013800b00d20e1c0698e3a80170e14005401390fa13a400a40058862009400c8005047a00041c180128033008c00c8017069a10d407589af002e0a8406a4023802e0d340588019086a01ec271823d01e6017c31180bb01ae0bbc34680cb135e2274150809b00662ee2007c05f00ea00f2000c32b0002022c2f5843501d60114087803e8003005c1a6832b00120c5410d8023001e035c00c838d01b200ac2ba87930c4e14240758045027602a476380dd000100ae5ae8be917220b8c538402381821e8c66a400f802e035c10d83150656002400c838d00c2030c5bc805518a204e426b8023001e0364022893b0202052c0c780cf0181007e1958026803b00ac00f8009002e009c00e8b4d147e2d6429d8099167200dc06183b711ba1aea00fc01d002e009c016801f005e00c4127803b04522bba01dc017004e007401780090a7627a453087dd1b6a19e431a809f0886173c01d8575002900ee2c08be88063005c01380090a7627a40e7867f0cf21afc31a8c7f0fba064c2238232805f00745f28017004e35a46d2402b871a007600b802700120dec00e80a5007600bc067802b006214ec01c8b591c7611e40e783ab0cfe2fdc32283a30e8a02f2018c0cf002e009c01880a5002e009c5a7878716a20e8c58e8581086a015a017c01d014a2a94017809d15ad00ee00b8027001203bc51f8a1b0063093c34b867b0e2237342c0401d80120dec00b8027006229b450d8a3f04a2298c538801d04620132018c01700120dec0138043005a2abc5ac8b5d169e033c01d848f0f0e00545a883a3006202d40254043821600240218aaf15b62b44114803b04e636d2021c0270012033c0218afd16b22d745a7803b0f0e00545a883fb0105010e004802703ba010a026c04f07462992021c04301120eac026404f945e29ac51f810914350006000804e80bf00044fe405b800205f202cc00101d1015e00080b880970004057403d800225ba017c001005e2b641f78019004e01a456d805b12b500be000848901fe0064013838700d2286c0048adb08da00ec1d18ad306d60dec2628ad1005e012c1dc848f007a1f641ab85cf0aa215f2026c3a317ed010e5ac8adb182a002c00b8027003a2c440268109008501361f48bf6807b14ec26281e909ba13aa018c5d50aea08845ab400b870e00c401e8bc500160064013400b95b6305400484e314da0bac33f86450caa0d2c1d5801d00162fdc021c3a3181900f600083150436235c004803b803200d629d8026806300245ac8019004e14ec1c380a68017305458883fb00150056000895a80070054013800907020e1400e80a3147e2d3455780cf18fe1b043238693167a00c411e8de5000500c60048aaf169a009c5a782e516a2138404a81e50f6d00561c280710002005c1958069028e120409983810022079407685cf0bde00540548551016602da016c02d070e08240498017004e00c412787c71ad2072455d4031805a07d41c380930706005c0138687159e2f945ed80351ba20022016c017003b0074018801d004e11e401d80a514e200f45f480090e4a1b04323802c807b29c41c28c1503ba002201dc0a515bd007601d8069070a00742c4403b80121cdc1288027049e11e46b48229014a379c2c483370baa0282018c0310012009c23a8285039e19e431a867b0e2200741c283a3007614ec22282330ede023201dc01d00620e8c004802708ea0a140e7867f0c8a0e14021857314da303456d80891b9e025c0a783ed1d563022018c009003a0e1401383b1006214ec3e94031800223f46f3825c803b009c00e8a61159e1a5c33f86450f8e0024016cde51b9d007600e8da51bce1cda00ec037004e11d40168365140e0ecc35e823d049e2c6439b871319be0b6400e402d87ee0cdc6d2402796b6009c537800703e60e1c02640299bce0ed2013c02700ca30a40168bef06f600a2016cb5b004e304c08c87b8805301345ad402787022fbc1c28be7006201a460b847b06c61b0434086b7095200f4004802d16b608040fb8b8f00522b7404087c3018a2e8c5ec8bf9012a043c0b1802700bd00b6000805714de00b401d8059182601a460b8be716262d6c20781f7171e07cc03c807d176901660168be716b6015c6128aee805b015c5ad8385185206746098b1314de00b437a86770cfe19e400486330c7e18d44d3837b17dd00ee5e38b5b00b2304c589805714de04a43e080f117de19fc35f837b0075016602b8a6f162604a40348c171912012c1c08bee80af0e1c0038b5b03e601365778be680772f9c589803b18de305c0348c130ef60d8a01ecc1300962f9c0348c1708f60464036400180ae00041c283b5007a016405f8113009a01bc03484b900d618ac04384270ed203dc0398ec10306099a039c001021a01cc123410d925a01343c7810d117205aa07bc08700de24b4089832280e724b4026807301ee072c3d14113800201641a6406f800201641a6804d059a0e140898001047a01ac037876900d210f2089c04d03cd04460678b74821b306c0008535174e2b840c28c1e821317541fd809681a714ec053c21b062a029a020c6190b1e090c02080d30bb21b9429b854481bf)) (q (ReplayFast.packedGroup 5 0x318c49880cd02e500060018001001625ac450810300e9002e31780030016229c4b3858f07b604b41578ca8801701d477781030082227a000c003000221ba003c003079e25544a78007083610cc213889b12a225342d9813707b603e44314007879e253c65e80b101ce218a002c623064a0f3c00180d7000a14ec29c80070b1e002c3ad8067015614aa005c00310de218c743893b02f216cc434400781ae259c43389570f963bbc2d5400581ae053c3118003000a21bc4318e8710ca219c49d858f0db621a2002c0d70c46000c3e58ba50d561c540028cf70eb603d44af87a90f4a25341b6800d1a623a0a002c00312ce253c4ab893b1dde17644b040018b9e000402e801f09c6001401a8008800b043c03a84e3000e385c03d80f31dde0014005842305da2f22002c10f00ea138c0798eef1822109c0038e1700162f2417680850009002e15785aa800f173c000805d021e01d41a68cbb060a004403a8eef05de16d415780270026001c162800b0b2226440244007800e03f4538401389ca139c1938eef0206108c00d87710eda30443a08739084e1a9c34f886905aa037c2db858d0b22162c200401190be040c44b400b912a2172002c2c110d1000e0288431076a34bc21a850d002e0324000c005000600041c1801100e100060028003005208f400b834d0176000408289e50ee5000e002858100461cdc6f385890006137c0058027005a004a001cac70006062c11e8737032a023c134800b0f8e009c00280250032007412880290b12011c01887bc803b002c0138005012600842c0801c8043024c0fa8209004e001400587c708260d9c3608681004200ba012c0630c5e377a010c00b0f8e104c6d880248007002c3e38ac7043a009c001800703e600a42c4802b055e008401980190f7a103c55789c700fd00ae26f80270056004e0028013002a13a44cd82c1069a2602015c0290006002c013838b0039009603b800880070094002802f0016009c2b9802d00060072012c737005600943de4033804a1cda018cde71a7100ae128800b0f8e009c002802b0252359c0108019008e00be2c0858880432b1c39b8005047a014c6ef8321004206ac048402b804e00140094029800a160200ec4e30f8e007401583f70052379c27187368053138c19b401d8056138c11e8843020e00a400e83fd145e138c36b80090072119c1db8672803b138c4218107047a00a40718b0714c2002400e8143177214ec0948058805b1ef41fe87c68057138c2c440298706079436b4025801600a2011c00b076900665a3824f1591002e00c800b070a007200cc00b004e001c1c4837f041207cc71d80090032) (q (ReplayFast.packedGroup 2 0x32f407d400180020014003893b0006002c0068869038220e443386f110dd00363ad889f12ce03444b0400b800a069c19a80071276000c30f895f054221944ab889d12b204443ce4001800e24ec001861f0162350c08785810002257c4328957113a25640d18a57026e0d1446888f9065600d41a682af058a) (ReplayFast.packedGroup 1 0x48005016232f40018001002a10cc003400581ae0cd4002805a800f043c00740058012000606b800101b6000c07080e5018e3bbc02080ad084e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19679 : (runProg 6 (evenMask 217) (s19679,get4 s19679 0) p19679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h70 h82 h88 h90 h100 h102 h104 h106 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2285 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2286 100) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s19679 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4768,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z984,Z6555,Z984,Z984⟩,⟨(R Z2212 u44 44),(R (R (R Z7549 u24 24) u88 88) u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u1 Z200 1),(R Z5055 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1282 u90 90),Z6829,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u113 Z2568 113),Z3496⟩,⟨⟨Z463,(R (R Z5339 u26 26) u90 90),Z463,Z463⟩,⟨Z1516,(R (R Z7068 u24 24) u88 88),Z1516,Z1516⟩,(R u102 Z2791 102),Z3765⟩,⟨⟨(R u15 Z733 15),(R Z5737 u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z7290 u82 82),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R (R (R Z3014 u90 90) u106 106) u124 124),Z4158⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4824 u26 26) u90 90) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,(R Z6721 u70 70),Z1027,Z1027⟩,⟨Z2358,Z7642,Z2358,Z2358⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z270 u38 38),(R (R Z5110 u26 26) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1382,Z6880,Z1382,Z1382⟩,(R u113 Z2634 113),Z3591⟩,⟨⟨(R u79 Z555 79),(R Z5402 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1551 u90 90),Z7117,(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u127 Z2834 127),Z3847⟩,⟨⟨(R u15 Z761 15),(R Z5872 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,(R (R Z7408 u24 24) u88 88),Z1923,Z1923⟩,Z3084,(R (R Z4378 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R Z6751 u82 82),Z1082,Z1082⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z7839,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,Z3372⟩,⟨⟨(R u79 Z341 79),Z5197,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1413,(R Z6934 u70 70),Z1413,Z1413⟩,Z2700,Z3641⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5535 u26 26) u90 90) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1644,(R (R Z7195 u82 82) u104 104),Z1644,Z1644⟩,Z2886,Z3878⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6087 u70 70),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,(R (R Z7506 u24 24) u88 88),Z2016,Z2016⟩,(R u127 Z3154 127),(R Z4486 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R (R Z6796 u24 24) u88 88),Z1148,Z1148⟩,(R u113 Z2534 113),Z3439⟩,⟨⟨(R u1 Z411 1),(R Z5261 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1482,(R Z6971 u70 70),Z1482,Z1482⟩,(R u113 Z2745 113),Z3697⟩,⟨⟨Z695,(R (R (R Z5572 u26 26) u90 90) u107 107),Z695,Z695⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z7227 u82 82),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u113 Z2943 113),(R Z4022 u106 106)⟩,⟨⟨Z951,(R (R Z6363 u24 24) u88 88),Z951,Z951⟩,⟨(R (R Z2130 u106 106) u107 107),(R (R Z7525 u24 24) u88 88),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,Z3210,(R Z4662 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4776,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1004,Z6587,Z1004,Z1004⟩,⟨Z2312,(R (R Z7554 u24 24) u88 88),Z2312,Z2312⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z211 1),Z5072,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1287,Z6848,Z1287,Z1287⟩,(R u113 Z2575 113),Z3531⟩,⟨⟨(R Z484 u26 26),(R Z5356 u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1530,(R (R Z7086 u24 24) u88 88),Z1530,Z1530⟩,(R u102 Z2796 102),Z3794⟩,⟨⟨(R u79 Z743 79),(R Z5818 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1860 100),(R (R Z7310 u24 24) u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z3018,(R (R Z4198 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,Z4856,Z35,Z35⟩,⟨Z1053,(R Z6728 u70 70),Z1053,Z1053⟩,⟨(R u112 Z2377 112),Z7677,(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u127 Z3294 127)⟩,⟨⟨Z300,Z5127,Z300,Z300⟩,⟨Z1390,(R Z6895 u70 70),Z1390,Z1390⟩,Z2647,Z3614⟩,⟨⟨Z579,(R (R Z5420 u26 26) u90 90),Z579,Z579⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7136,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2846 127),Z3859⟩,⟨⟨(R u79 Z786 79),(R (R Z5974 u24 24) u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1967 102),Z7432,(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R Z3094 u44 44),(R (R (R Z4395 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4935 u76 76) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1086,(R Z6755 u82 82),Z1086,Z1086⟩,(R u49 Z2515 49),Z3392⟩,⟨⟨Z349,(R (R Z5222 u26 26) u90 90),Z349,Z349⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z6946 u24 24) u70 70) u88 88),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,(R u49 Z2712 49),Z3649⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5540 u26 26) u90 90) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1655,(R (R (R Z7203 u24 24) u82 82) u88 88),Z1655,Z1655⟩,(R (R Z2908 u88 88) u104 104),Z3882⟩,⟨⟨(R Z886 u26 26),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z7511 u24 24) u88 88),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u127 Z3165 127),Z4522⟩⟩,⟨⟨⟨Z152,(R (R (R Z4974 u26 26) u76 76) u90 90),Z152,Z152⟩,⟨Z1171,(R (R Z6800 u24 24) u88 88),Z1171,Z1171⟩,(R u113 Z2540 113),Z3454⟩,⟨⟨(R u1 Z426 1),(R (R Z5296 u106 106) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1496,(R Z6980 u70 70),Z1496,Z1496⟩,Z2768,Z3719⟩,⟨⟨Z710,(R (R (R Z5579 u26 26) u90 90) u124 124),Z710,Z710⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z7235 u82 82),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,(R u113 Z2953 113),Z4046⟩,⟨⟨Z964,(R (R Z6371 u24 24) u88 88),Z964,Z964⟩,⟨(R Z2135 u107 107),(R (R Z7530 u24 24) u88 88),(R Z2135 u107 107),(R Z2135 u107 107)⟩,Z3220,(R Z4733 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4785 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z6667,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2326,(R (R Z7563 u24 24) u88 88),Z2326,Z2326⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z237 65),(R Z5082 u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1363,Z6859,Z1363,Z1363⟩,(R u49 Z2598 49),Z3542⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z5367 u107 107),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1540,(R (R Z7092 u24 24) u88 88),Z1540,Z1540⟩,Z2806,Z3813⟩,⟨⟨(R u79 Z748 79),(R (R Z5826 u107 107) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1893 u38 38),(R (R Z7319 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z3025 63),Z4270⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4887 u106 106) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1064,Z6738,Z1064,Z1064⟩,⟨(R u112 (R u102 Z2388 102) 112),Z7719,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,Z3317⟩,⟨⟨(R u15 Z315 15),(R Z5146 u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1399,(R (R Z6905 u70 70) u82 82),Z1399,Z1399⟩,(R Z2672 u36 36),Z3618⟩,⟨⟨(R Z591 u44 44),(R (R (R Z5514 u26 26) u90 90) u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7157 u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2852 127),Z3864⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5999,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R (R Z7494 u24 24) u88 88) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,Z3124,(R (R Z4410 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4940 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1096,(R Z6760 u82 82),Z1096,Z1096⟩,(R u113 Z2526 113),Z3412⟩,⟨⟨(R Z377 u24 24),(R (R (R Z5228 u26 26) u90 90) u106 106),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1454,(R (R (R Z6950 u24 24) u70 70) u88 88),Z1454,Z1454⟩,(R u113 Z2727 113),Z3668⟩,⟨⟨Z676,(R (R Z5561 u26 26) u90 90),Z676,Z676⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2912,(R (R Z3919 u26 26) u90 90)⟩,⟨⟨Z917,Z6314,Z917,Z917⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z7515 u24 24) u88 88) u104 104),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,Z3182,Z4550⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4980 u76 76),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1180 u88 88),(R (R Z6805 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u49 Z2544 49),Z3464⟩,⟨⟨(R u65 Z441 65),Z5316,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1502,(R Z6999 u70 70),Z1502,Z1502⟩,(R Z2778 u38 38),Z3733⟩,⟨⟨(R Z719 u70 70),(R (R (R Z5586 u26 26) u90 90) u124 124),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1788 u36 36),(R Z7253 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2961,(R (R (R Z4067 u26 26) u76 76) u90 90)⟩,⟨⟨Z969,(R (R Z6386 u24 24) u88 88),Z969,Z969⟩,⟨Z2144,(R (R Z7538 u24 24) u88 88),Z2144,Z2144⟩,Z3224,(R (R Z4744 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4819 u26 26) u90 90) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1021 u88 88),(R (R Z6714 u70 70) u82 82),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2347 u111 111),Z7568,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u63 Z3265 63)⟩,⟨⟨Z255,(R (R Z5104 u26 26) u90 90),Z255,Z255⟩,⟨Z1371,Z6870,Z1371,Z1371⟩,(R u113 Z2622 113),Z3575⟩,⟨⟨(R u15 Z518 15),(R Z5390 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1547 u90 90),Z7108,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u63 Z2815 63),Z3829⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5844 u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u102 Z1899 102),(R (R Z7399 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R Z3068 u107 107) u124 124),Z4310⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1074,Z6742,Z1074,Z1074⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7766,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3324⟩,⟨⟨(R u79 Z331 79),(R Z5178 u107 107),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1403,(R (R Z6916 u70 70) u82 82),Z1403,Z1403⟩,(R u100 Z2685 100),Z3633⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5525 u26 26) u90 90) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2862,Z3873⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1978,(R (R Z7502 u24 24) u88 88),Z1978,Z1978⟩,Z3149,Z4438⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4951 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z6779 u24 24) u88 88),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,(R u113 Z2530 113),Z3432⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z5233 u26 26) u90 90) u124 124),(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨Z1478,(R (R (R Z6955 u24 24) u70 70) u88 88),Z1478,Z1478⟩,(R u113 Z2738 113),Z3689⟩,⟨⟨Z690,(R (R (R Z5567 u26 26) u90 90) u106 106),Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2921 49),(R (R Z3994 u26 26) u90 90)⟩,⟨⟨Z940,(R (R Z6354 u24 24) u88 88),Z940,Z940⟩,⟨Z2083,(R (R Z7520 u24 24) u88 88),Z2083,Z2083⟩,Z3198,Z4637⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z5030 u76 76) u107 107),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1273,(R Z6822 u104 104),Z1273,Z1273⟩,(R u49 Z2548 49),Z3489⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5333 u26 26) u90 90) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1509,(R Z7026 u70 70),Z1509,Z1509⟩,Z2783,Z3746⟩,⟨⟨(R Z723 u70 70),(R Z5692 u106 106),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R Z1817 u107 107),(R (R Z7276 u82 82) u104 104),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R Z2989 u26 26),(R (R Z4136 u26 26) u90 90)⟩,⟨⟨Z974,(R (R Z6398 u24 24) u88 88),Z974,Z974⟩,⟨Z2154,(R (R Z7544 u24 24) u88 88),Z2154,Z2154⟩,Z3229,Z4751⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4770 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z985,Z6563,Z985,Z985⟩,⟨(R Z2214 u44 44),(R (R (R Z7550 u24 24) u88 88) u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u1 Z201 1),(R (R Z5059 u26 26) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1283 u90 90),Z6838,(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u113 Z2569 113),Z3498⟩,⟨⟨Z472,Z5341,Z472,Z472⟩,⟨Z1520,(R (R Z7083 u24 24) u88 88),Z1520,Z1520⟩,(R u102 Z2793 102),Z3773⟩,⟨⟨(R u15 Z737 15),(R Z5738 u107 107),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z7293 u24 24) u88 88),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4825 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1039,(R Z6722 u70 70),Z1039,Z1039⟩,⟨Z2367,Z7646,Z2367,Z2367⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z271 u38 38),(R (R Z5112 u26 26) u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1387,(R (R Z6884 u70 70) u82 82),Z1387,Z1387⟩,(R u113 Z2635 113),Z3593⟩,⟨⟨Z567,(R (R Z5406 u107 107) u124 124),Z567,Z567⟩,⟨(R Z1552 u90 90),Z7124,(R Z1552 u90 90),(R Z1552 u90 90)⟩,(R u127 Z2837 127),Z3848⟩,⟨⟨(R u15 Z763 15),(R Z5955 u70 70),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1955 102),(R (R Z7409 u24 24) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3086,(R (R Z4390 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4924 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1083,(R Z6752 u82 82),Z1083,Z1083⟩,(R u49 Z2509 49),Z3375⟩,⟨⟨(R u79 Z343 79),(R Z5201 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1414,(R Z6936 u70 70),Z1414,Z1414⟩,(R u49 Z2701 49),Z3642⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5536 u26 26) u90 90) u107 107),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1645,(R Z7196 u82 82),Z1645,Z1645⟩,Z2896,Z3879⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6142 u104 104),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2022,(R (R Z7508 u24 24) u88 88),Z2022,Z2022⟩,(R u127 Z3162 127),Z4494⟩⟩,⟨⟨⟨Z139,(R (R (R Z4971 u26 26) u76 76) u90 90),Z139,Z139⟩,⟨(R Z1153 u24 24),(R (R Z6797 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2536 113),Z3445⟩,⟨⟨(R u1 Z414 1),(R Z5266 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,(R Z6972 u70 70),Z1490,Z1490⟩,Z2753,Z3701⟩,⟨⟨Z703,(R (R (R Z5574 u26 26) u90 90) u107 107),Z703,Z703⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7228 u82 82),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u113 Z2946 113),(R Z4026 u107 107)⟩,⟨⟨Z952,(R (R Z6366 u24 24) u88 88),Z952,Z952⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z7527 u24 24) u88 88),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3212,(R Z4670 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4777 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1005,(R Z6602 u104 104),Z1005,Z1005⟩,⟨Z2314,(R (R Z7556 u24 24) u88 88),Z2314,Z2314⟩,(R u127 Z3252 127)⟩,⟨⟨(R u1 Z212 1),(R (R Z5074 u26 26) u90 90),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1341,Z6852,Z1341,Z1341⟩,Z2594,Z3536⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5362,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1534,(R (R (R Z7088 u24 24) u88 88) u104 104),Z1534,Z1534⟩,(R u102 Z2798 102),Z3795⟩,⟨⟨(R u79 Z744 79),(R (R Z5821 u106 106) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u63 Z3019 63),(R (R Z4258 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4857 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1057,(R Z6730 u70 70),Z1057,Z1057⟩,⟨(R u112 Z2378 112),Z7691,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R u15 Z302 15),(R Z5131 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1392,(R Z6897 u70 70),Z1392,Z1392⟩,Z2665,Z3615⟩,⟨⟨(R Z587 u44 44),(R (R (R Z5424 u26 26) u90 90) u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7152 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2847 127),Z3860⟩,⟨⟨(R u79 Z787 79),(R (R Z5975 u24 24) u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u102 Z1971 102) u104 104),Z7451,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R Z3095 u44 44),(R (R (R Z4396 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4936 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1093,(R Z6756 u82 82),Z1093,Z1093⟩,(R u49 Z2518 49),Z3395⟩,⟨⟨Z353,(R (R Z5223 u26 26) u90 90),Z353,Z353⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R (R Z6947 u24 24) u70 70) u88 88),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,(R u49 Z2717 49),Z3661⟩,⟨⟨(R u79 Z659 79),(R (R Z5541 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1656 u88 88),(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R (R Z2909 u88 88) u104 104),Z3883⟩,⟨⟨Z887,(R Z6199 u82 82),Z887,Z887⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z7512 u24 24) u88 88),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u127 Z3166 127),(R Z4526 u106 106)⟩⟩,⟨⟨⟨Z158,(R (R (R Z4976 u26 26) u76 76) u90 90),Z158,Z158⟩,⟨(R Z1176 u88 88),(R (R Z6802 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2541,Z3456⟩,⟨⟨(R u65 Z434 65),(R Z5297 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1497,(R Z6989 u70 70),Z1497,Z1497⟩,(R Z2774 u38 38),Z3721⟩,⟨⟨Z713,(R (R Z5580 u26 26) u90 90),Z713,Z713⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z7238 u82 82),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R u113 Z2955 113),(R Z4058 u76 76)⟩,⟨⟨Z965,(R (R (R Z6373 u24 24) u88 88) u104 104),Z965,Z965⟩,⟨Z2141,(R (R (R Z7532 u24 24) u88 88) u104 104),Z2141,Z2141⟩,Z3221,(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4792 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z6691,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2342 u111 111),(R (R Z7564 u24 24) u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z238 65),(R Z5086 u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1366,Z6860,Z1366,Z1366⟩,(R u49 Z2608 49),Z3553⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5368,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1541,(R (R Z7093 u24 24) u88 88),Z1541,Z1541⟩,(R u63 Z2808 63),Z3820⟩,⟨⟨(R u79 Z749 79),(R Z5827 u107 107),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1894 u38 38),Z7340,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3037 63),Z4282⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4902,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,Z6739,Z1070,Z1070⟩,⟨(R u112 (R u102 Z2389 102) 112),Z7755,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,Z3318⟩,⟨⟨(R u15 Z318 15),Z5147,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1400,(R (R Z6907 u70 70) u82 82),Z1400,Z1400⟩,(R Z2673 u36 36),Z3619⟩,⟨⟨Z618,(R (R (R Z5515 u26 26) u90 90) u107 107),Z618,Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7159,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2855,Z3865⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z6013,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u102 (R Z1975 u70 70) 102),(R (R Z7495 u24 24) u88 88),(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,(R u63 Z3127 63),(R (R (R Z4416 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4941 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1102 u24 24),(R Z6761 u82 82),(R Z1102 u24 24),(R Z1102 u24 24)⟩,(R u113 Z2527 113),Z3417⟩,⟨⟨(R Z378 u24 24),(R (R (R Z5229 u26 26) u90 90) u107 107),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1467,(R (R (R Z6951 u24 24) u70 70) u88 88),Z1467,Z1467⟩,(R u113 Z2731 113),Z3684⟩,⟨⟨Z682,(R (R (R Z5564 u26 26) u90 90) u124 124),Z682,Z682⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2914 49),(R Z3974 u76 76)⟩,⟨⟨Z922,(R Z6322 u104 104),Z922,Z922⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R Z7516 u24 24) u88 88),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,Z3188,(R Z4622 u106 106)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z4989 u76 76) u124 124),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1257 u26 26),(R Z6811 u104 104),(R Z1257 u26 26),(R Z1257 u26 26)⟩,(R u49 Z2545 49),Z3465⟩,⟨⟨(R u65 Z446 65),(R Z5320 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1503,(R Z7000 u70 70),Z1503,Z1503⟩,(R Z2779 u38 38),Z3735⟩,⟨⟨Z720,(R Z5606 u124 124),Z720,Z720⟩,⟨(R Z1789 u36 36),(R Z7254 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2965,(R Z4090 u76 76)⟩,⟨⟨Z970,(R (R Z6390 u24 24) u88 88),Z970,Z970⟩,⟨Z2145,(R (R (R Z7539 u24 24) u88 88) u104 104),Z2145,Z2145⟩,Z3226,(R Z4748 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4820 u26 26) u90 90) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z6717 u24 24) u70 70) u88 88),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2348,Z7633,Z2348,Z2348⟩,(R u63 Z3266 63)⟩,⟨⟨Z261,(R (R Z5107 u26 26) u90 90),Z261,Z261⟩,⟨Z1375,Z6871,Z1375,Z1375⟩,(R u113 Z2624 113),Z3577⟩,⟨⟨(R u15 Z519 15),(R (R Z5397 u106 106) u107 107),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1548 u90 90),(R Z7111 u104 104),(R Z1548 u90 90),(R Z1548 u90 90)⟩,(R u63 Z2820 63),Z3830⟩,⟨⟨Z758,(R (R Z5852 u106 106) u124 124),Z758,Z758⟩,⟨(R u102 Z1900 102),(R (R Z7400 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3073,(R (R Z4314 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4910 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,Z6744,Z1075,Z1075⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7819 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3326⟩,⟨⟨(R u79 Z334 79),(R (R Z5194 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1404,(R (R (R Z6918 u24 24) u70 70) u88 88),Z1404,Z1404⟩,(R u100 Z2689 100),Z3635⟩,⟨⟨Z643,(R (R (R Z5530 u26 26) u90 90) u124 124),Z643,Z643⟩,⟨Z1629,(R Z7176 u82 82),Z1629,Z1629⟩,Z2871,Z3874⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z6047 u24 24) u70 70) u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2001,(R (R Z7503 u24 24) u88 88),Z2001,Z2001⟩,(R u127 Z3151 127),Z4458⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),Z6780,(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,(R u113 Z2531 113),Z3433⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),(R (R Z5234 u26 26) u90 90),(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨Z1479,(R (R (R Z6956 u24 24) u70 70) u88 88),Z1479,Z1479⟩,(R u113 Z2739 113),Z3690⟩,⟨⟨Z691,(R (R (R Z5569 u26 26) u90 90) u106 106),Z691,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2929 49),Z3998⟩,⟨⟨Z948,(R (R Z6355 u24 24) u88 88),Z948,Z948⟩,⟨Z2084,(R (R Z7522 u24 24) u88 88),Z2084,Z2084⟩,Z3200,(R Z4642 u124 124)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5035 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1274,Z6823,Z1274,Z1274⟩,(R u49 Z2549 49),Z3491⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5334 u26 26) u90 90) u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1510,(R Z7033 u70 70),Z1510,Z1510⟩,(R u102 Z2787 102),Z3747⟩,⟨⟨(R u15 Z727 15),(R Z5726 u107 107),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z7279 u82 82),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R Z2990 u26 26),Z4138⟩,⟨⟨Z978,(R (R Z6399 u24 24) u88 88),Z978,Z978⟩,⟨Z2155,(R (R Z7545 u24 24) u88 88),Z2155,Z2155⟩,(R u63 Z3233 63),(R (R Z4754 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4771,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z986,Z6571,Z986,Z986⟩,⟨Z2295,(R (R (R Z7551 u24 24) u88 88) u104 104),Z2295,Z2295⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z206 1),Z5062,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1285 u90 90),Z6842,(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u113 Z2572 113),Z3524⟩,⟨⟨(R Z480 u26 26),(R Z5345 u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1528,(R (R Z7084 u24 24) u88 88),Z1528,Z1528⟩,Z2794,Z3774⟩,⟨⟨(R u15 Z741 15),Z5751,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z7308 u24 24) u88 88),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R (R Z3016 u90 90) u106 106),Z4170⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4831 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1048,(R Z6723 u70 70),Z1048,Z1048⟩,⟨(R (R Z2370 u38 38) u48 48),Z7651,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z272 u38 38),(R (R (R Z5113 u26 26) u90 90) u124 124),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1388,(R (R (R Z6887 u24 24) u70 70) u88 88),Z1388,Z1388⟩,(R u113 Z2636 113),Z3595⟩,⟨⟨Z573,(R Z5407 u107 107),Z573,Z573⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7131,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2840 127),Z3854⟩,⟨⟨(R u15 Z764 15),(R Z5962 u82 82),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1956 102),(R (R Z7410 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R Z3092 u44 44),(R (R (R Z4393 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z4926 u76 76),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1084,(R Z6753 u82 82),Z1084,Z1084⟩,(R u49 Z2510 49),Z3378⟩,⟨⟨(R u79 Z344 79),Z5203,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1425,(R Z6940 u70 70),Z1425,Z1425⟩,(R u49 Z2706 49),Z3644⟩,⟨⟨(R u79 Z656 79),(R (R Z5537 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1653 u88 88),(R Z7201 u82 82),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R Z2906 u104 104),Z3880⟩,⟨⟨Z877,Z6163,Z877,Z877⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z7509 u24 24) u88 88),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u127 Z3163 127),Z4502⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4972 u26 26) u76 76) u90 90) u106 106),Z141,Z141⟩,⟨(R Z1154 u24 24),(R (R Z6798 u24 24) u88 88),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2537 113),Z3451⟩,⟨⟨(R u1 Z415 1),Z5267,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1494,(R (R Z6975 u70 70) u104 104),Z1494,Z1494⟩,Z2755,Z3716⟩,⟨⟨Z707,(R (R (R (R Z5575 u26 26) u90 90) u107 107) u124 124),Z707,Z707⟩,⟨(R Z1736 u36 36),(R (R Z7231 u82 82) u104 104),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u113 Z2947 113),Z4030⟩,⟨⟨Z960,(R (R Z6367 u24 24) u88 88),Z960,Z960⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R Z7528 u24 24) u88 88),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,Z3214,Z4698⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4782 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1006,(R Z6630 u104 104),Z1006,Z1006⟩,⟨Z2318,(R (R Z7561 u24 24) u88 88),Z2318,Z2318⟩,(R u127 Z3253 127)⟩,⟨⟨(R u1 Z213 1),Z5077,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1343,Z6853,Z1343,Z1343⟩,(R u49 Z2595 49),Z3538⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5365,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1535,(R (R Z7089 u24 24) u88 88),Z1535,Z1535⟩,(R u102 Z2799 102),Z3799⟩,⟨⟨(R u79 Z745 79),(R Z5823 u107 107),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z7317 u24 24) u88 88),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R u63 Z3023 63),Z4262⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4858,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1058,(R Z6731 u82 82),Z1058,Z1058⟩,⟨(R u102 Z2382 102),Z7693,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z308 15),Z5137,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,(R Z6900 u70 70),Z1393,Z1393⟩,(R Z2670 u36 36),Z3616⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5429 u26 26) u90 90) u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7154 u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z2849 127),Z3861⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5991,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),(R Z7472 u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,(R Z3096 u44 44),(R (R (R Z4398 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4938 u26 26) u76 76) u90 90),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1094,(R (R Z6757 u82 82) u104 104),Z1094,Z1094⟩,(R u49 Z2524 49),Z3397⟩,⟨⟨Z360,(R (R Z5224 u26 26) u90 90),Z360,Z360⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z6948 u24 24) u70 70) u88 88),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,(R u49 Z2718 49),Z3663⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5559 u26 26) u90 90) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1657 u88 88),(R (R (R Z7205 u24 24) u82 82) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R (R Z2910 u88 88) u104 104),Z3885⟩,⟨⟨(R Z888 u26 26),(R (R Z6238 u24 24) u88 88),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2029 u111 111),(R (R Z7513 u24 24) u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3175,Z4534⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R (R Z4977 u26 26) u76 76) u90 90) u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1177 u88 88),(R (R Z6803 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u49 Z2542 49),Z3458⟩,⟨⟨(R u65 Z437 65),(R Z5302 u107 107),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1499,(R Z6991 u70 70),Z1499,Z1499⟩,(R Z2776 u38 38),Z3722⟩,⟨⟨Z716,(R (R (R Z5584 u26 26) u90 90) u124 124),Z716,Z716⟩,⟨Z1765,(R Z7247 u82 82),Z1765,Z1765⟩,(R u113 Z2956 113),(R (R (R Z4065 u26 26) u76 76) u90 90)⟩,⟨⟨Z966,(R (R (R Z6374 u24 24) u88 88) u104 104),Z966,Z966⟩,⟨Z2142,(R (R Z7535 u24 24) u88 88),Z2142,Z2142⟩,Z3222,(R (R (R Z4737 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4813 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z6695,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2344 u111 111),(R (R Z7565 u24 24) u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z5102 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1369,(R Z6865 u104 104),Z1369,Z1369⟩,(R u49 Z2610 49),Z3561⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z5371 u124 124),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1542,(R (R Z7094 u24 24) u88 88),Z1542,Z1542⟩,(R u63 Z2811 63),Z3823⟩,⟨⟨(R u79 Z751 79),(R Z5837 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1896 u38 38),Z7344,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3057 127),(R Z4286 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4904 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1071,Z6740,Z1071,Z1071⟩,⟨(R u102 Z2394 102),Z7758,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3320⟩,⟨⟨(R u15 Z320 15),(R Z5166 u107 107),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1401,(R (R (R Z6910 u70 70) u82 82) u104 104),Z1401,Z1401⟩,(R u100 Z2679 100),Z3620⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5519 u26 26) u90 90) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,Z7162,Z1606,Z1606⟩,Z2859,Z3866⟩,⟨⟨Z811,Z6015,Z811,Z811⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R Z7499 u24 24) u88 88),(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,(R u63 Z3128 63),(R (R Z4418 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4945 u76 76) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1111,(R Z6763 u82 82),Z1111,Z1111⟩,(R u113 Z2528 113),Z3418⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z5230 u26 26) u90 90),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1470,(R (R (R (R Z6952 u24 24) u70 70) u88 88) u104 104),Z1470,Z1470⟩,(R u113 Z2732 113),Z3686⟩,⟨⟨Z688,(R (R Z5565 u26 26) u90 90),Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2917 49),Z3978⟩,⟨⟨Z924,(R (R Z6350 u24 24) u88 88),Z924,Z924⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z7518 u24 24) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z3194,(R Z4626 u107 107)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z5010 u76 76) u124 124),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1259 u26 26),Z6820,(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2546 49),Z3467⟩,⟨⟨(R u65 Z447 65),(R (R Z5328 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1504,(R (R Z7020 u70 70) u104 104),Z1504,Z1504⟩,Z2781,Z3739⟩,⟨⟨(R Z721 u70 70),(R Z5656 u106 106),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u100 Z1797 100),(R Z7255 u82 82),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2977,Z4126⟩,⟨⟨Z972,(R (R Z6394 u24 24) u88 88),Z972,Z972⟩,⟨Z2146,(R (R Z7542 u24 24) u88 88),Z2146,Z2146⟩,Z3227,(R (R Z4749 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4821 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z6718 u70 70),Z1023,Z1023⟩,⟨Z2354,(R Z7636 u104 104),Z2354,Z2354⟩,(R u63 Z3268 63)⟩,⟨⟨Z268,(R (R (R Z5108 u26 26) u90 90) u106 106),Z268,Z268⟩,⟨Z1376,Z6873,Z1376,Z1376⟩,(R u113 Z2632 113),Z3579⟩,⟨⟨(R u15 Z531 15),(R Z5400 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1549 u90 90),Z7112,(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u63 Z2826 63),Z3832⟩,⟨⟨(R u15 Z759 15),(R (R Z5855 u107 107) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1901 102),(R (R Z7401 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z3075,(R (R Z4370 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4919 u76 76) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,Z6747,Z1076,Z1076⟩,⟨(R u112 (R u108 Z2492 108) 112),(R Z7822 u104 104),(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,Z3352⟩,⟨⟨(R u79 Z335 79),Z5195,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1411,(R Z6920 u70 70),Z1411,Z1411⟩,(R u100 Z2692 100),Z3637⟩,⟨⟨(R u79 Z645 79),(R (R Z5531 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1630 u24 24),(R (R (R Z7188 u24 24) u82 82) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R Z2883 u24 24),Z3875⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6063 u70 70),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2002,(R (R Z7504 u24 24) u88 88),Z2002,Z2002⟩,(R u127 Z3152 127),Z4470⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R Z6794 u24 24) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,(R u113 Z2532 113),Z3434⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5236,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1480,(R (R (R Z6957 u24 24) u70 70) u88 88),Z1480,Z1480⟩,(R u113 Z2743 113),Z3691⟩,⟨⟨Z692,(R (R (R (R Z5570 u26 26) u90 90) u106 106) u124 124),Z692,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2932 49),Z4002⟩,⟨⟨Z949,(R (R Z6358 u24 24) u88 88),Z949,Z949⟩,⟨Z2108,(R (R Z7523 u24 24) u88 88),Z2108,Z2108⟩,Z3201,Z4646⟩⟩,⟨⟨⟨Z194,(R (R Z5041 u76 76) u106 106),Z194,Z194⟩,⟨Z1277,Z6825,Z1277,Z1277⟩,(R u49 Z2550 49),Z3493⟩,⟨⟨Z455,(R (R Z5337 u26 26) u90 90),Z455,Z455⟩,⟨Z1514,(R (R (R Z7039 u24 24) u82 82) u88 88),Z1514,Z1514⟩,(R u102 Z2789 102),Z3756⟩,⟨⟨(R u15 Z730 15),Z5731,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1847 100),(R Z7282 u82 82),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R (R Z3012 u106 106) u124 124),Z4142⟩,⟨⟨Z979,Z6535,Z979,Z979⟩,⟨Z2156,(R (R (R Z7546 u24 24) u88 88) u104 104),Z2156,Z2156⟩,(R u63 Z3235 63),Z4757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4773,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z990,(R Z6574 u104 104),Z990,Z990⟩,⟨Z2300,(R (R Z7553 u24 24) u88 88),Z2300,Z2300⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z207 1),(R Z5071 u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1286 u90 90),Z6847,(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u113 Z2573 113),Z3525⟩,⟨⟨(R Z483 u26 26),Z5352,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1529,(R (R Z7085 u24 24) u88 88),Z1529,Z1529⟩,(R u102 Z2795 102),Z3793⟩,⟨⟨(R u79 Z742 79),(R (R Z5817 u106 106) u107 107),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z7309 u24 24) u88 88),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R (R (R Z3017 u90 90) u106 106) u124 124),Z4186⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4852 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1052,(R (R Z6724 u70 70) u104 104),Z1052,Z1052⟩,⟨(R u112 (R u102 Z2376 102) 112),(R Z7670 u104 104),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R Z273 u38 38),(R (R Z5114 u26 26) u90 90),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1389,(R Z6891 u70 70),Z1389,Z1389⟩,Z2645,Z3613⟩,⟨⟨Z576,(R Z5417 u124 124),Z576,Z576⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7133,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2841 127),Z3858⟩,⟨⟨(R u15 Z766 15),Z5970,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1958 102),Z7423,(R u102 Z1958 102),(R u102 Z1958 102)⟩,Z3093,(R (R (R Z4394 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4930 u76 76) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1085,(R Z6754 u82 82),Z1085,Z1085⟩,(R u49 Z2514 49),Z3380⟩,⟨⟨(R u79 Z346 79),(R Z5206 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z6945 u70 70),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,(R u49 Z2707 49),Z3645⟩,⟨⟨(R u79 Z657 79),(R (R Z5539 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1654 u88 88),(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R Z2907 u88 88),Z3881⟩,⟨⟨(R Z885 u26 26),(R (R (R Z6177 u24 24) u82 82) u88 88),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7510 u24 24) u88 88),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u127 Z3164 127),Z4510⟩⟩,⟨⟨⟨Z146,(R (R (R (R Z4973 u26 26) u76 76) u90 90) u107 107),Z146,Z146⟩,⟨Z1168,(R (R (R Z6799 u24 24) u88 88) u104 104),Z1168,Z1168⟩,(R u113 Z2538 113),Z3452⟩,⟨⟨(R u1 Z424 1),(R Z5285 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1495,(R Z6979 u70 70),Z1495,Z1495⟩,Z2764,Z3718⟩,⟨⟨Z709,(R (R (R Z5576 u26 26) u90 90) u107 107),Z709,Z709⟩,⟨(R Z1737 u38 38),(R Z7232 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u113 Z2952 113),(R Z4042 u124 124)⟩,⟨⟨Z961,(R (R Z6370 u24 24) u88 88),Z961,Z961⟩,⟨(R Z2134 u106 106),(R (R Z7529 u24 24) u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3218,Z4726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4783,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1016,(R Z6638 u104 104),Z1016,Z1016⟩,⟨Z2319,(R (R Z7562 u24 24) u88 88),Z2319,Z2319⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z232 65),(R Z5081 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1361,Z6857,Z1361,Z1361⟩,(R u49 Z2597 49),Z3540⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z5366 u106 106),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1536,(R (R Z7091 u24 24) u88 88),Z1536,Z1536⟩,Z2801,Z3810⟩,⟨⟨(R u79 Z747 79),(R Z5825 u107 107),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,(R (R Z7318 u24 24) u88 88),Z1871,Z1871⟩,(R u63 Z3024 63),Z4266⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4884 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1063,(R (R Z6734 u24 24) u88 88),Z1063,Z1063⟩,⟨(R u102 Z2383 102),Z7696,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u15 Z309 15),(R Z5141 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1394,(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),Z1394,Z1394⟩,(R Z2671 u36 36),Z3617⟩,⟨⟨(R Z590 u44 44),(R (R Z5510 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7156 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2850 127),Z3863⟩,⟨⟨(R u79 Z792 79),Z5995,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R Z7489 u24 24) u88 88),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,(R Z3097 u44 44),(R (R Z4402 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4939 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,(R Z6758 u82 82),Z1095,Z1095⟩,(R u113 Z2525 113),Z3399⟩,⟨⟨Z366,(R (R Z5227 u26 26) u90 90),Z366,Z366⟩,⟨Z1447,(R (R (R Z6949 u24 24) u70 70) u88 88),Z1447,Z1447⟩,(R u49 Z2719 49),Z3665⟩,⟨⟨Z671,(R (R (R Z5560 u26 26) u90 90) u107 107),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2911 u88 88) u104 104),Z3886⟩,⟨⟨(R Z889 u26 26),(R (R Z6294 u24 24) u88 88),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2040,(R (R Z7514 u24 24) u88 88),Z2040,Z2040⟩,Z3177,(R Z4546 u124 124)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z4978 u26 26) u76 76) u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1179 u88 88),(R (R Z6804 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u49 Z2543 49),Z3460⟩,⟨⟨(R u65 Z440 65),(R Z5312 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1500,(R Z6995 u70 70),Z1500,Z1500⟩,(R Z2777 u38 38),Z3724⟩,⟨⟨(R Z718 u70 70),(R (R Z5585 u26 26) u90 90),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R Z1786 u36 36),(R Z7251 u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u113 Z2958 113),(R (R (R Z4066 u26 26) u76 76) u90 90)⟩,⟨⟨Z967,(R (R (R Z6375 u24 24) u88 88) u104 104),Z967,Z967⟩,⟨Z2143,(R (R Z7537 u24 24) u88 88),Z2143,Z2143⟩,Z3223,(R Z4740 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4815 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1020 u82 82),(R Z6713 u70 70),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R Z2345 u111 111),(R (R Z7566 u24 24) u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3264⟩,⟨⟨(R Z244 u70 70),(R (R Z5103 u26 26) u90 90),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1370,(R Z6866 u104 104),Z1370,Z1370⟩,(R u113 Z2621 113),Z3572⟩,⟨⟨Z512,Z5372,Z512,Z512⟩,⟨Z1546,Z7107,Z1546,Z1546⟩,(R u63 Z2814 63),Z3826⟩,⟨⟨(R u79 Z754 79),(R (R Z5838 u106 106) u107 107),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1897,Z7352,Z1897,Z1897⟩,(R u127 Z3062 127),Z4294⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4905 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1072,(R Z6741 u104 104),Z1072,Z1072⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7765,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3321⟩,⟨⟨(R u79 Z328 79),(R Z5177 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1402,(R (R Z6911 u70 70) u82 82),Z1402,Z1402⟩,(R u100 Z2683 100),Z3632⟩,⟨⟨(R u15 Z622 15),(R (R Z5521 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1627 u24 24),Z7169,(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2860,Z3868⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6042 u70 70),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,(R (R Z7501 u24 24) u88 88),Z1977,Z1977⟩,(R u63 Z3140 63),Z4422⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4950 u76 76) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R Z6765 u24 24) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,(R u113 Z2529 113),Z3420⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z5232 u26 26) u90 90),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1471,(R (R (R Z6953 u24 24) u70 70) u88 88),Z1471,Z1471⟩,(R u113 Z2733 113),Z3688⟩,⟨⟨Z689,(R (R (R (R Z5566 u26 26) u90 90) u106 106) u107 107),Z689,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2920 49),Z3986⟩,⟨⟨Z937,(R (R Z6353 u24 24) u88 88),Z937,Z937⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R Z7519 u24 24) u88 88),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,Z3195,Z4630⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5011 u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1260 u26 26),Z6821,(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2547 49),Z3488⟩,⟨⟨(R u65 Z449 65),(R (R Z5329 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1508,(R Z7023 u70 70),Z1508,Z1508⟩,(R u102 Z2782 102),Z3741⟩,⟨⟨(R Z722 u70 70),Z5662,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u100 Z1798 100),(R Z7256 u82 82),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R Z2987 u26 26),(R (R Z4134 u26 26) u90 90)⟩,⟨⟨Z973,(R (R Z6395 u24 24) u88 88),Z973,Z973⟩,⟨Z2153,(R (R Z7543 u24 24) u88 88),Z2153,Z2153⟩,Z3228,(R Z4750 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4823 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R Z6719 u70 70),Z1025,Z1025⟩,⟨Z2355,Z7641,Z2355,Z2355⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z269 u38 38),(R (R (R Z5109 u26 26) u90 90) u107 107),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1381,Z6878,Z1381,Z1381⟩,(R u113 Z2633 113),Z3589⟩,⟨⟨(R u79 Z550 79),(R (R Z5401 u106 106) u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1550,Z7114,Z1550,Z1550⟩,Z2829,Z3843⟩,⟨⟨(R u15 Z760 15),(R Z5856 u107 107),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1906 102),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3082,(R (R Z4374 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4921 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1081,(R (R (R Z6750 u24 24) u82 82) u88 88),Z1081,Z1081⟩,⟨(R u112 (R u108 Z2493 108) 112),(R Z7829 u104 104),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,Z3357⟩,⟨⟨(R u79 Z340 79),Z5196,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1412,(R (R (R Z6932 u24 24) u70 70) u88 88),Z1412,Z1412⟩,(R Z2695 u124 124),Z3639⟩,⟨⟨(R u79 Z646 79),(R (R Z5534 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1631 u24 24),(R Z7192 u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R Z2884 u24 24),Z3876⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6067 u70 70),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,(R (R (R Z7505 u24 24) u88 88) u104 104),Z2015,Z2015⟩,(R u127 Z3153 127),Z4482⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1129,(R (R Z6795 u24 24) u88 88),Z1129,Z1129⟩,(R u113 Z2533 113),Z3437⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),(R Z5245 u124 124),(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨Z1481,(R (R (R Z6958 u24 24) u70 70) u88 88),Z1481,Z1481⟩,(R u113 Z2744 113),Z3696⟩,⟨⟨Z694,(R (R (R Z5571 u26 26) u90 90) u106 106),Z694,Z694⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z7215 u82 82),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u113 Z2940 113),Z4006⟩,⟨⟨Z950,(R (R Z6362 u24 24) u88 88),Z950,Z950⟩,⟨Z2128,(R (R (R Z7524 u24 24) u88 88) u104 104),Z2128,Z2128⟩,Z3208,(R Z4654 u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5042 u76 76) u107 107),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1280,Z6826,Z1280,Z1280⟩,(R u49 Z2551 49),Z3495⟩,⟨⟨Z459,(R (R (R Z5338 u26 26) u90 90) u124 124),Z459,Z459⟩,⟨Z1515,(R Z7043 u82 82),Z1515,Z1515⟩,Z2790,Z3763⟩,⟨⟨(R u15 Z731 15),(R Z5733 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1848 100),(R Z7289 u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R Z3013 u90 90) u124 124),Z4146⟩,⟨⟨Z980,Z6539,Z980,Z980⟩,⟨Z2209,(R (R (R Z7548 u24 24) u88 88) u104 104),Z2209,Z2209⟩,(R u63 Z3240 63),Z4765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19679 ok19679)
