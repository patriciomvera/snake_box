import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s31361 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 107764488110136) (lf 57349)) (node (lf 1319063) (lf 1134999473395925016) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 102266795671606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789388489) (lf 1099000919389798492) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 110512261177481) (lf 3277139) (lf 134156257230956) (lf 110512261177481)) (node (lf 128105521160329) (lf 7822203199355556839452) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605092909203) (lf 1008906378532192310) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040714415) (lf 8559955859918876213260) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035172900632860393480) (lf 3539325) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957927) (lf 117659019165736) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 9298276022413756923988) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130791) (lf 1044916484390125588) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378259) (lf 8264843985735028801552) (lf 1946378259) (lf 1946378259)) (node (lf 1614019) (lf 116553870311468) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 1099000916034355242) (lf 942187) (lf 942187)) (node (lf 1139548161054572732) (lf 101166478721066) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1089541) (lf 3359023) (lf 108864268189756) (lf 1089541)) (node (lf 6509830161) (lf 12214255640) (lf 6509830161) (lf 6509830161)) (node (lf 59928551661581) (lf 123157785346106) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 91268592222216) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 3375457) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723179) (lf 7896107269240841109532) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045589) (lf 8265096218100487585864) (lf 64327672045589) (lf 64327672045589)) (node (lf 16175194345) (lf 801717702841729036) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570207763) (lf 878297595318222876) (lf 5570207763) (lf 5570207763)) (node (lf 66524279021593) (lf 1080956277062467624) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555767885) (lf 1004413776705437704) (lf 53332555767885) (lf 53332555767885)) (node (lf 136905775554793) (lf 111060607123476) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1286173) (lf 927820693310373904) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 1008923970718318636) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 909824987639660594) (lf 7047258181) (lf 7047258181)) (node (lf 2023663) (lf 882803388063301680) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1613957) (lf 3391803) (lf 8560235113882099269700) (lf 1613957)) (node (lf 30239724216359) (lf 954873077803057176) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040714383) (lf 16107044940) (lf 16040714383) (lf 16040714383)) (node (lf 62129722662989) (lf 1098953083654111240) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 86321394720901) (lf 3309929) (lf 86321394720901) (lf 86321394720901)) (node (lf 96218677297294) (lf 8265096193911231774748) (lf 96218677297294) (lf 96218677297294)) (node (lf 1098999269653364884) (lf 1008922871206674508) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846315731) (lf 9002839847275296391180) (lf 16846315731) (lf 16846315731))) (node (node (lf 46731190542357) (lf 13087719478) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399648923) (lf 1135002771930857516) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766813) (lf 9396019212) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255135803) (lf 828753594659766310) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230805) (lf 119856431841296) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489772093634) (lf 116559910174766) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274567) (lf 14966882372) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 1062957271447273520) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 129755928952906) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 1117015860944044056) (lf 57727649128487) (lf 57727649128487)) (node (lf 131956429406352) (lf 123159664394326) (lf 131956429406352) (lf 131956429406352)) (node (lf 138554371817700) (lf 8707773004689676255240) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9731956871) (lf 3309941) (lf 9731956871) (lf 9731956871)) (node (lf 11216124826914795094032) (lf 92364077367336) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108007568553853078) (lf 8265096221399022469198) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104933028053) (lf 120955675049996) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5838921751) (lf 16913031292) (lf 5838921751) (lf 5838921751)) (node (lf 139100906021021) (lf 954863182198259756) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843423) (lf 9932890132) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672658288700) (lf 8707773021182350671910) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939724) (lf 8265123208911926280208) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15638012101) (lf 8265042160611307880494) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642341) (lf 14093639762) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522833) (lf 1044956066809086000) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 90119) (lf 3162407) (lf 111063023042616) (lf 90119)) (node (lf 1269903) (lf 109955994976280) (lf 1269903) (lf 1269903)) (node (lf 981897982089117834) (lf 116560447045686) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803241) (lf 6272523563778688778248) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 900812294115631236) (lf 3424597) (lf 9003074085033454960744) (lf 900812294115631236)) (node (lf 90068884478223274941366282) (lf 109961632350236) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929188018558074372242) (lf 1008908577555447866) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856913457) (lf 6936723446222775697420) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10035244966473436856328) (lf 3441023) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 135802102669479) (lf 138549740404776) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 8855446081551400173658) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577880247) (lf 101165002326036) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107127827) (lf 7379454313390888255504) (lf 6107127827) (lf 6107127827)) (node (lf 1613893) (lf 136347495530540) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 111057050353712) (lf 1892581) (lf 1892581)) (node (lf 1056887) (lf 103365502009386) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 127555966140476) (lf 1409392645)) (node (lf 1319057) (lf 13825064984) (lf 1319057) (lf 1319057)) (node (lf 12249124504285601103884) (lf 113263120072776) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846266603) (lf 6936741458422261956616) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 3490145) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416781) (lf 9150485866255372320796) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510330785989) (lf 8265123239698251857992) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986913395) (lf 891789696731316236) (lf 7986913395) (lf 7986913395))) (node (node (lf 10403094675) (lf 13087604776) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297257) (lf 9298113868637915480104) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555702301) (lf 14966390792) (lf 53332555702301) (lf 53332555702301)) (node (lf 136905708437736) (lf 9002956945263654748180) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 33537050976269) (lf 1080943082922672144) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630687948871) (lf 1117012562409111596) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906709733) (lf 12348809272) (lf 15906709733) (lf 15906709733)) (node (lf 8658067577) (lf 882806686598234160) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 129755526299716) (lf 4764803079)) (node (lf 100617059377319) (lf 117653516156952) (lf 100617059377319) (lf 100617059377319)) (node (lf 16174932169) (lf 117661569302606) (lf 16174932169) (lf 16174932169)) (node (lf 68726792429613) (lf 8560117987306438590472) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 85771571798154) (lf 3244397) (lf 85771571798154) (lf 85771571798154)) (node (lf 26941189365801) (lf 8043744272225569259548) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 1008923970718318668) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8560136003903971360780) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670533) (lf 13826023502) (lf 117108525670533) (lf 117108525670533)) (node (lf 846779546229620890) (lf 622636) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 139103053717661) (lf 1062926485121916940) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980598971) (lf 990883183661023270) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223348365) (lf 138548129792016) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 131953073193006) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927463) (lf 1062972120760156228) (lf 16040927463) (lf 16040927463)) (node (lf 3178761) (lf 13556596784) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133852209159) (lf 3244363) (lf 9003074068540780544074) (lf 40133852209159)) (node (lf 57728185999369) (lf 6420223628153316507676) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618231379) (lf 131956025983066) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211047) (lf 129751499767816) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706443) (lf 3424633) (lf 13892706443) (lf 13892706443)) (node (lf 11289920815357025861650) (lf 1116985074618040360) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626206978075) (lf 8265123242996786741326) (lf 67626206978075) (lf 67626206978075)) (node (lf 1135043461982863588) (lf 8560280119092047478796) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429905047) (lf 79167790186512) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 954865381221548076) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 1062930883168428052) (lf 1843297) (lf 1843297)) (node (lf 139105067245805) (lf 134151559610406) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270351) (lf 85767007469592) (lf 270351) (lf 270351)) (node (lf 1044945627757707400) (lf 927837185985052718) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642281) (lf 1099000918718709842) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375385) (lf 1099008059235991600) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3424553) (lf 129754720993336) (lf 1204357)) (node (lf 1826959) (lf 117653515894808) (lf 1826959) (lf 1826959)) (node (lf 51132458688581) (lf 131953610063926) (lf 51132458688581) (lf 51132458688581)) (node (lf 9150666052579048063144) (lf 76974940848136) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5033271307) (lf 3391835) (lf 5033271307) (lf 5033271307)) (node (lf 128655344124075) (lf 119857237147676) (lf 128655344124075) (lf 128655344124075)) (node (lf 51132995625029) (lf 981894675969966152) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380161132323242088) (lf 765688905688498188) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731940489) (lf 878294295977984016) (lf 9731940489) (lf 9731940489)) (node (lf 1107986675685277862) (lf 7600959370658021179432) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725987057755) (lf 1826879) (lf 68725987057755) (lf 68725987057755)) (node (lf 9150697582724241866934) (lf 7453367392674450538516) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550643867) (lf 8855193839290336739344) (lf 12550643867) (lf 12550643867)) (node (lf 97926681079912863791333380) (lf 981897974504865836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 778288) (lf 1925351) (lf 1925351)) (node (lf 1007727) (lf 8560172049193664806954) (lf 1007727) (lf 1007727)))) (node (node (node (lf 10000343173) (lf 3162419) (lf 108864805060676) (lf 10000343173)) (node (lf 352291) (lf 16107044888) (lf 352291) (lf 352291)) (node (lf 12322920488879339946054) (lf 131954818023496) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040943787) (lf 828737101985349640) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559941) (lf 3195235) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941189349415) (lf 981870486714155036) (lf 26941189349415) (lf 26941189349415)) (node (lf 117112149942421) (lf 954876376337989708) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255332403) (lf 1044912086343614476) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161207443) (lf 548908) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487979) (lf 819750793317302316) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556701) (lf 1062924286098661384) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905574121656) (lf 134150351650836) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 85835946946058649289785356) (lf 8855220860888101011472) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98530627489893313900199942) (lf 1135030259721961516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443613413) (lf 12617244732) (lf 16443613413) (lf 16443613413)) (node (lf 8658034785) (lf 1062950674377408560) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 9003002007648207601732) (lf 10134560903)) (node (lf 127005875364007) (lf 138546787221528) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174932113) (lf 136353267253326) (lf 16174932113) (lf 16174932113)) (node (lf 110016382146554406048989228) (lf 8707709954294892953608) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1140973579) (lf 3408241) (lf 1140973579) (lf 1140973579)) (node (lf 62125695688745) (lf 8855446047466539712540) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104422856248573974) (lf 1117012562409111628) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727597867093) (lf 8117450174931155845132) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 116558232961156) (lf 15033172035) (lf 116558232961156) (lf 116558232961156)) (node (lf 1126002723126591642) (lf 14630469676) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1135030266232520860) (lf 81370236190740) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846250171) (lf 8560118003799113007142) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719763613) (lf 954842291477512208) (lf 121508719763613) (lf 121508719763613)) (node (lf 57729259986953) (lf 819750794793762862) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1004423676470984774) (lf 16040911047) (lf 16040911047)) (node (lf 3178765) (lf 1098989367538040880) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40134926016521) (lf 3359055) (lf 8560280157574954451026) (lf 40134926016521)) (node (lf 12416524455) (lf 10469343260) (lf 12416524455) (lf 12416524455)) (node (lf 102158438020456222141603906) (lf 136354475212896) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194347) (lf 9003074032256896827400) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133053122240658) (lf 783718699239850024) (lf 133053122240658) (lf 133053122240658)) (node (lf 104576584825608357357895706) (lf 8265123246295321624660) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1135043461982748884) (lf 9003074034455920082956) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 18143619751945) (lf 954842291477086224) (lf 18143619751945) (lf 18143619751945)) (node (lf 1540280) (lf 109956263641132) (lf 1540280) (lf 1540280)) (node (lf 12987084341976450695200) (lf 11140849702) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067180221) (lf 846770192460939306) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778267) (lf 1134992876326060056) (lf 778267) (lf 778267)) (node (lf 58829040082955) (lf 1135002771931103278) (lf 58829040082955) (lf 58829040082955)) (node (lf 108807751456828358694338600) (lf 15571083368) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490073) (lf 108863597101106) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204363) (lf 3244331) (lf 7453367414664683094076) (lf 1204363)) (node (lf 2214830097) (lf 138546786959384) (lf 2214830097) (lf 2214830097)) (node (lf 51132458688525) (lf 12482871354) (lf 51132458688525) (lf 51132458688525)) (node (lf 9150666052578913616040) (lf 666607514862911496) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9597722763) (lf 3178845) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350187) (lf 138548935098396) (lf 33538393350187) (lf 33538393350187)) (node (lf 46734814781461) (lf 7896134315027861192776) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577380161132323209264) (lf 7453250294686092181516) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1204243) (lf 13087408144) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 8855337967672552390696) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 74773166424072) (lf 51133398294557) (lf 51133398294557)) (node (lf 66528306077753) (lf 8560172037099036901396) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627467) (lf 819734300642869264) (lf 12550627467) (lf 12550627467)) (node (lf 1026937276696404162) (lf 1008922871206674476) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1089999768121016514) (lf 127550328660016) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 115457138689183988937637950) (lf 127554758180906) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1155205) (lf 3506487) (lf 8117477227315245695044) (lf 1155205)) (node (lf 1867944) (lf 1008906378532012056) (lf 1867944) (lf 1867944)) (node (lf 16040714443) (lf 14227767372) (lf 16040714443) (lf 16040714443)) (node (lf 9224444023324234301610) (lf 9127198728) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217805837) (lf 3342691) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 7822347314543632957468) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206549) (lf 1080977167783411788) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662547) (lf 7231952416195958210572) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 113262784528428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94902964506261946789871642) (lf 963865983540641836) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103322218715) (lf 882782499154460684) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615707) (lf 765703199339659302) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663780156267462668) (lf 9664299024) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118211393167559) (lf 102266258800686) (lf 118211393167559) (lf 118211393167559)) (node (lf 2007269) (lf 1004411581708681284) (lf 2007269) (lf 2007269)) (node (lf 3195139) (lf 945863679390810160) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 127556637229126) (lf 13355835527)) (node (lf 1035927981128999046) (lf 1080981565829988376) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16175079569) (lf 123159530176596) (lf 16175079569) (lf 16175079569)) (node (lf 1135039063399416036) (lf 9002893888271801679880) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301723147) (lf 3506545) (lf 5301723147) (lf 5301723147)) (node (lf 62125695672337) (lf 11274649640) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804116066455) (lf 1135030259721961548) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028083) (lf 108861046964236) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1677910035) (lf 16107724912) (lf 1677910035) (lf 1677910035)) (node (lf 68723570860061) (lf 16912449580) (lf 68723570860061) (lf 68723570860061)) (node (lf 794719) (lf 1004410478975811604) (lf 794719) (lf 794719)) (node (lf 68727732084845) (lf 107763280150566) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121508719730829) (lf 7896134284241535614992) (lf 121508719730829) (lf 121508719730829)) (node (lf 1477237857281687560) (lf 7600959373956556062766) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15503777959) (lf 990902975072010314) (lf 15503777959) (lf 15503777959)) (node (lf 3375377) (lf 14764703792) (lf 3375377) (lf 3375377)))) (node (node (node (lf 92918464454791) (lf 3490127) (lf 129757136912476) (lf 92918464454791)) (node (lf 128105521160359) (lf 1116978477548273692) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410953392339) (lf 138555109113976) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040943823) (lf 7231790286609372577804) (lf 16040943823) (lf 16040943823))) (node (node (lf 26939175854089) (lf 3416479) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339772796967) (lf 102265856147496) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 9150593983432754987092) (lf 138003542139083) (lf 138003542139083)) (node (lf 7986896951) (lf 93468420816916) (lf 7986896951) (lf 7986896951))) (node (node (lf 10330428900450345598996) (lf 6420169578360718196752) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 565315) (lf 1080973869248479276) (lf 565315) (lf 565315)) (node (lf 843877) (lf 909820589593149482) (lf 843877) (lf 843877)) (node (lf 139104664395965) (lf 1044928579018031146) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 516111) (lf 900812289282998296) (lf 516111) (lf 516111)) (node (lf 99740291233317385855918146) (lf 9150539919346505515054) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 132506789404873) (lf 16375513183) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440925) (lf 127555295051826) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 90117) (lf 3473695) (lf 8707746009480191049784) (lf 90117)) (node (lf 1319055) (lf 95660598984728) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 109963377180726) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789388457) (lf 1062977062656868447) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 900799099506311300) (lf 3293523) (lf 8707908158857985982556) (lf 900799099506311300)) (node (lf 1044936279962468488) (lf 8855220867485170778140) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361344659) (lf 1080963973643862070) (lf 133605361344659) (lf 133605361344659)) (node (lf 8855513644349823500462) (lf 8707529812508821061644) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035244958226898321416) (lf 3359103) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 101717107957911) (lf 123156577386536) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 8265123247394833252438) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130775) (lf 1062930883168043028) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946378251) (lf 756683905188560912) (lf 1946378251) (lf 1946378251)) (node (lf 1630403) (lf 117653516156972) (lf 1630403) (lf 1630403)) (node (lf 942147) (lf 122608163455024) (lf 942147) (lf 942147)) (node (lf 1139548160517701820) (lf 8707691958588081111082) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 872488965) (lf 3408175) (lf 8707755018878469062716) (lf 872488965)) (node (lf 10805813393) (lf 12482723864) (lf 10805813393) (lf 10805813393)) (node (lf 59929625468941) (lf 131953878499386) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255266891) (lf 8560036922513145774088) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624270987) (lf 3408225) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964941) (lf 8043681221830785957916) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135043605) (lf 9150539933640156676168) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175177961) (lf 828739301008605196) (lf 16175177961) (lf 16175177961))) (node (node (lf 3422773267) (lf 10469269532) (lf 3422773267) (lf 3422773267)) (node (lf 11511308765289750265880) (lf 1134999473396219944) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725987057749) (lf 945830694914506760) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775554745) (lf 8707773011286746021908) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15944730714125) (lf 954842291477250064) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834058006599) (lf 1117010363385823276) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852630117) (lf 1004418177570586674) (lf 7852630117) (lf 7852630117)) (node (lf 2023647) (lf 945853783786012720) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1105927) (lf 3506491) (lf 9002956971651933814852) (lf 1105927)) (node (lf 56628540203047) (lf 1008916274136809496) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532717255) (lf 16643981388) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930637) (lf 7748434226463977652232) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 702640716170477700) (lf 3342697) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130853629149350) (lf 8855392004271011168284) (lf 130853629149350) (lf 130853629149350)) (node (lf 1098995421161226388) (lf 1080980466318344268) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846315699) (lf 7231970430594467725324) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981044251920580612) (lf 13087752250) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 138001394393267) (lf 12214255660) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218709) (lf 14966423564) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599027) (lf 882796790993518630) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386186381) (lf 123154966773776) (lf 103914386186381) (lf 103914386186381)) (node (lf 7896134315035445444742) (lf 117659421818926) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274535) (lf 990899676537126980) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 1098986069003108400) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3424585) (lf 134153975529546) (lf 1122313)) (node (lf 57728185999399) (lf 1135030259721961496) (lf 57728185999399) (lf 57728185999399)) (node (lf 1080987069697294480) (lf 131955757547606) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 138554573168868) (lf 115457848393736) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 11745239183) (lf 3252619) (lf 11745239183) (lf 11745239183)) (node (lf 11216124826914660876304) (lf 954855485616783400) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798001593970114710) (lf 8855392031758801862734) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641205973) (lf 127552744914956) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429642899) (lf 119852807847971) (lf 14429642899) (lf 14429642899)) (node (lf 16980091037) (lf 963870381587218476) (lf 16980091037) (lf 16980091037)) (node (lf 1827035) (lf 14966489108) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672121417788) (lf 120957419880486) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414155484147122316) (lf 85764859985944) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13490495625) (lf 8855337970971087274030) (lf 13490495625) (lf 13490495625)) (node (lf 62129454227497) (lf 14966997074) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178773) (lf 1062970465587003440) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 115461069619256) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 5100634136) (lf 1826971) (lf 1826971)) (node (lf 1053955576127045770) (lf 117659958689846) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789159081) (lf 630578717843881992) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1138699) (lf 3359063) (lf 1138699) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 10469605404) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206032956583854226) (lf 8265069188806141919290) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 62129722695729) (lf 91268860657676) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 79724190736521) (lf 3473791) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669463) (lf 8855256902879259574312) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 9150593986731289870426) (lf 1810525) (lf 1810525)) (node (lf 16577781975) (lf 103364025614356) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 756683907336044560) (lf 6107389979) (lf 6107389979)) (node (lf 46734412161093) (lf 138546787221548) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 122609103093808) (lf 1925349) (lf 1925349)) (node (lf 1056879) (lf 8560136020396645777450) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 8707908141265799938108) (lf 4630618117)) (node (lf 15100813457) (lf 14227767320) (lf 15100813457) (lf 15100813457)) (node (lf 1695823) (lf 116561655005256) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 93467615510536) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723149) (lf 927827290380402716) (lf 59927477723149) (lf 59927477723149)) (node (lf 134705007206611) (lf 8855419050058031251528) (lf 134705007206611) (lf 134705007206611)) (node (lf 7852679251) (lf 909804095509233676) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 900812289282998307) (lf 12013707411) (lf 12013707411)) (node (lf 16711622825) (lf 9298167911833444024360) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057693) (lf 990866691188293640) (lf 68725987057693) (lf 68725987057693)) (node (lf 1121531563521933496) (lf 120956211920916) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129237020685) (lf 1116971880478507024) (lf 51129237020685) (lf 51129237020685)) (node (lf 47834057990151) (lf 1135026961187029036) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443580645) (lf 14966784056) (lf 16443580645) (lf 16443580645)) (node (lf 8658067569) (lf 891813885987192880) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 134153572876356) (lf 2617368583)) (node (lf 96218610196615) (lf 119852807847960) (lf 96218610196615) (lf 96218610196615)) (node (lf 13893181585) (lf 119860592590926) (lf 13893181585) (lf 13893181585)) (node (lf 68726792233005) (lf 8707691939896383438856) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 85771370446980) (lf 3309933) (lf 85771370446980) (lf 85771370446980)) (node (lf 26941189365777) (lf 8265105201110486532124) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426781003847) (lf 1080981565829988428) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867123) (lf 8707709956493916209164) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 85771907383428) (lf 14227767331) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126003273486450858) (lf 13825065004) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1135030266232520916) (lf 1062972117002059788) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846315739) (lf 1044926379994775590) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506840682645) (lf 900799095412162576) (lf 121506840682645) (lf 121506840682645)) (node (lf 1646665) (lf 136351119769646) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 1099000917779185732) (lf 16577798375) (lf 16577798375)) (node (lf 3211529) (lf 990902974870536240) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13745036271621) (lf 3342667) (lf 120960372670546) (lf 13745036271621)) (node (lf 10920724719606218145800) (lf 92369446043676) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 63228026200147) (lf 136354072559706) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584211023) (lf 134149546344456) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 3449251) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 1134999473395957800) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033349713947) (lf 8043744303011894837332) (lf 50033349713947) (lf 50033349713947)) (node (lf 1135043461982863572) (lf 8707854071681992327180) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 963870385950048390) (lf 9663873040) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516143) (lf 1008908577555300396) (lf 516143) (lf 516143)) (node (lf 1585337444088922204) (lf 1062972117538930708) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 139105067245789) (lf 8707854085975643488294) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778273) (lf 1008892084880637976) (lf 778273) (lf 778273)) (node (lf 1663051) (lf 1008901980485681198) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 14764728412) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408153) (lf 101167015591986) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597573) (lf 3522857) (lf 134152767569976) (lf 1597573)) (node (lf 999887088542466190) (lf 119852807585816) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 59928551710789) (lf 136351656640566) (lf 59928551710789) (lf 59928551710789)) (node (lf 8855486620552901755048) (lf 8559919828922833928200) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2885804043) (lf 3440987) (lf 2885804043) (lf 2885804043)) (node (lf 128654538793098) (lf 123155772080156) (lf 128654538793098) (lf 128654538793098)) (node (lf 64327672045651) (lf 1008916274136842312) (lf 64327672045651) (lf 64327672045651)) (node (lf 111225898279995991999184944) (lf 6789167508031340363788) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10805715085) (lf 107212047745040) (lf 10805715085) (lf 10805715085)) (node (lf 1107986675685277846) (lf 7822320299542938452008) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332555816989) (lf 666607518017028104) (lf 53332555816989) (lf 53332555816989)) (node (lf 2039929) (lf 7748515297854340235284) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 9297915697060171284496) (lf 14698127515) (lf 14698127515)) (node (lf 97926681115941660810297348) (lf 1008919572671741996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 1826864) (lf 1990887) (lf 1990887)) (node (lf 1007711) (lf 8707746001783609655338) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1122437) (lf 3326259) (lf 8560181070686570725444) (lf 1122437)) (node (lf 417827) (lf 16643981336) (lf 417827) (lf 417827)) (node (lf 12322920488879339945998) (lf 136352864600136) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846250187) (lf 846751500763267080) (lf 16846250187) (lf 16846250187))) (node (node (lf 24740957921293) (lf 3228003) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122169870) (lf 1008892084881031196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704470319253) (lf 963883575726948428) (lf 134704470319253) (lf 134704470319253)) (node (lf 7718199347) (lf 1062926485121531916) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013756563) (lf 1597484) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 900815587817930796) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718491165) (lf 1062972116733624328) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056315) (lf 8707854076080038838292) (lf 2056315) (lf 2056315))) (node (node (lf 85837127537679366701088780) (lf 100065222246416) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217785703672605851654) (lf 1135039055815114796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 990895278490615868) (lf 15906676933) (lf 15906676933)) (node (lf 8657969249) (lf 12616958000) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 8707908145663846449220) (lf 11208302727)) (node (lf 819750800968704134) (lf 1008919572671741976) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16175079625) (lf 138552290541646) (lf 16175079625) (lf 16175079625)) (node (lf 110016824868412175078228012) (lf 107761266884616) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1140973575) (lf 3441009) (lf 1140973575) (lf 1140973575)) (node (lf 62125695688721) (lf 9150593952646429409308) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116164807) (lf 1135026961187029068) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187077582389332) (lf 8560172032700990390284) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 954848892909928580) (lf 15033983072) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548349) (lf 15033172012) (lf 1548349) (lf 1548349)) (node (lf 1135028616763703452) (lf 122605479002132) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16846119099) (lf 8707691956389057855526) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386137229) (lf 963849490866470928) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259970569) (lf 9297978763947629002798) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1004418179181199434) (lf 16040911015) (lf 16040911015)) (node (lf 3244301) (lf 14093533232) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40134926082057) (lf 3408207) (lf 9003002015344788996178) (lf 40134926082057)) (node (lf 11342766217) (lf 900805692213264412) (lf 11342766217) (lf 11342766217)) (node (lf 102157552558725185994768402) (lf 138553498501216) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194343) (lf 6124985642184786214924) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 133053390676114) (lf 8855220874082240544808) (lf 133053390676114) (lf 133053390676114)) (node (lf 121510733439179) (lf 8855419056655101018196) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023543) (lf 91269397528596) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 1080943082922508304) (lf 31337759285257) (lf 31337759285257)) (node (lf 12617973920) (lf 927851479636181036) (lf 12617973920) (lf 12617973920)) (node (lf 1585337444088922144) (lf 14966636582) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 139105067049149) (lf 882798990016774186) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 188431) (lf 92361929850904) (lf 188431) (lf 188431)) (node (lf 58829979639883) (lf 8265069182209072152622) (lf 58829979639883) (lf 58829979639883)) (node (lf 108807751488355205487591464) (lf 15838576703) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522841) (lf 111062620389426) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597579) (lf 3326251) (lf 107764756545596) (lf 1597579)) (node (lf 6509830173) (lf 11677319192) (lf 6509830173) (lf 6509830173)) (node (lf 59928551710733) (lf 113262180548666) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925227) (lf 81372987424776) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 3244381) (lf 10403029131) (lf 10403029131)) (node (lf 26941055131661) (lf 8264961085922410414108) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327135158293) (lf 8265069196502723313736) (lf 64327135158293) (lf 64327135158293)) (node (lf 13577380161132188991536) (lf 93467883945996) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1543675923) (lf 13086588952) (lf 1543675923) (lf 1543675923)) (node (lf 31339772715033) (lf 927833887450169384) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605901) (lf 882780300131205128) (lf 68725718605901) (lf 68725718605901)) (node (lf 13872528070710259515496) (lf 8707745989688981749780) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14698111115) (lf 837748699420786704) (lf 14698111115) (lf 14698111115)) (node (lf 954873085387358340) (lf 1080980466318344236) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1876069) (lf 129757338239024) (lf 1876069) (lf 1876069)) (node (lf 2056439) (lf 129753781469226) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 8707773037675025088580) (lf 13221601413)) (node (lf 15302197380) (lf 1080963973643681816) (lf 15302197380) (lf 15302197380)) (node (lf 13893197967) (lf 14362001484) (lf 13893197967) (lf 13893197967)) (node (lf 1941613) (lf 990866690986606600) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017446539126980612) (lf 3178857) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384971431) (lf 7896134290838605381660) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470204565) (lf 1117005965339246668) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 101164465455116) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 123158389325868) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 1008901980485435436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 1004410478438940684) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615675) (lf 6936741474914936373286) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736230924) (lf 113259361976336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023060679) (lf 109962840309806) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876165) (lf 1004413780731969604) (lf 1876165) (lf 1876165)) (node (lf 3219847) (lf 13153894448) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3227975) (lf 129755660517446) (lf 11208417415)) (node (lf 1035927981531652230) (lf 1008926169741606936) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 131956429406408) (lf 131955623329876) (lf 131956429406408) (lf 131956429406408)) (node (lf 1135039063399416036) (lf 108860778528776) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301723143) (lf 3539313) (lf 5301723143) (lf 5301723143)) (node (lf 62125695639569) (lf 819747494782402600) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108007568553951430) (lf 1117024657037197388) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641320661) (lf 111060070252556) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1677910023) (lf 16643981347) (lf 1677910023) (lf 1677910023)) (node (lf 68723570745373) (lf 900819985864507436) (lf 68723570745373) (lf 68723570745373)) (node (lf 778331) (lf 1004411578487455764) (lf 778331) (lf 778331)) (node (lf 68727329366109) (lf 8560172046994641551398) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6936696433977169445004) (lf 8265069165716397735952) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13490512069) (lf 7822320302841473335342) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266164902) (lf 1062960569982378058) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408145) (lf 15570108464) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110510650499207) (lf 3539279) (lf 134155183489116) (lf 110510650499207)) (node (lf 12416524425) (lf 95667980976156) (lf 12416524425) (lf 12416524425)) (node (lf 133605092925651) (lf 8265042165009354391606) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040943791) (lf 7453151215494289850380) (lf 16040943791) (lf 16040943791))) (node (node (lf 18143082815497) (lf 3441021) (lf 18143082815497) (lf 18143082815497)) (node (lf 93694038668630720082395158) (lf 109962437656616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733373595) (lf 9298167936022699835476) (lf 121510733373595) (lf 121510733373595)) (node (lf 7986798647) (lf 882786895388868628) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330428900450345598984) (lf 85771570872336) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 581699) (lf 1117002666804314156) (lf 581699) (lf 581699)) (node (lf 942181) (lf 1004418177033715754) (lf 942181) (lf 942181)) (node (lf 139104127525053) (lf 1062942977795948586) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 778255) (lf 92364077334552) (lf 778255) (lf 778255)) (node (lf 99739700883462732043010058) (lf 8265123225404600696878) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506789404841) (lf 16376389748) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473693) (lf 134152364916786) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 286725) (lf 3490079) (lf 108863999754296) (lf 286725)) (node (lf 1826977) (lf 360472) (lf 1826977) (lf 1826977)) (node (lf 120410416439435) (lf 12214435894) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835899561) (lf 1099008059235991647) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7379454313395251101828) (lf 3342675) (lf 9003056064037875679324) (lf 7379454313395251101828)) (node (lf 1400875) (lf 100066027552796) (lf 1400875) (lf 1400875)) (node (lf 8929206034056162730178) (lf 8855337977568157040698) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1974385) (lf 6272640659568023879692) (lf 1974385) (lf 1974385))) (node (node (lf 10035244966473436872716) (lf 3383707) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 135802102669491) (lf 131952670539816) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 8855446079352376918102) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130743) (lf 1098959680723877908) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959660571) (lf 6420223621556246741008) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 123151745384492) (lf 1663171) (lf 1663171)) (node (lf 942115) (lf 107758515421232) (lf 942115) (lf 942115)) (node (lf 1139544861982818492) (lf 7231970447087142141994) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 8707773033276978577468) (lf 1409359877)) (node (lf 1319069) (lf 13422362648) (lf 1319069) (lf 1319069)) (node (lf 12249124504285601153092) (lf 136351925076026) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7181262891) (lf 8707610875103090622472) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3440993) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350157) (lf 8265042150715703230492) (lf 33538393350157) (lf 33538393350157)) (node (lf 12544308438262509879316) (lf 8043744296414825070664) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507124990184) (lf 846753699786522636) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5570256915) (lf 10469531676) (lf 5570256915) (lf 5570256915)) (node (lf 12416639145) (lf 8855364989270316662824) (lf 12416639145) (lf 12416639145)) (node (lf 53332555767837) (lf 1004418174752014344) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905775456441) (lf 115458653700116) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129237069845) (lf 981863889644126224) (lf 51129237069845) (lf 51129237069845)) (node (lf 56630151028807) (lf 1135024762163740716) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315693637) (lf 14966734898) (lf 7315693637) (lf 7315693637)) (node (lf 1958111) (lf 11945787440) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1006706695) (lf 3522875) (lf 120959433146436) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 1080973869248479256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 16912449612) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930605) (lf 97865662087176) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 702640716170477700) (lf 3178861) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130853629149326) (lf 9150539909450900865052) (lf 130853629149326) (lf 130853629149326)) (node (lf 9003002017000365523092) (lf 1135023662652096588) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16309182643) (lf 7453331359479384997900) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981046450943836164) (lf 13422362659) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399583387) (lf 12482723884) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890928797) (lf 990868890211549196) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980599019) (lf 891803990382477350) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230797) (lf 131951059927056) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486430125394151096454) (lf 119858445107246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798663) (lf 1004423676336767044) (lf 7986798663) (lf 7986798663)) (node (lf 3350935) (lf 13288128560) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271623) (lf 3490121) (lf 8707854105766852788298) (lf 13745036271623)) (node (lf 57727112241161) (lf 1135043453861691416) (lf 57727112241161) (lf 57727112241161)) (node (lf 131956429357200) (lf 136353804124246) (lf 131956429357200) (lf 131956429357200)) (node (lf 1957999) (lf 120955406614536) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 3375481) (lf 13892722831) (lf 13892722831)) (node (lf 1466419) (lf 1008898681950535720) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 8043744299713359953998) (lf 1794139) (lf 1794139)) (node (lf 139104664461525) (lf 129751768203276) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159239) (lf 138546787221539) (lf 12282159239) (lf 12282159239)) (node (lf 138551150198940) (lf 1116992771199516716) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827031) (lf 990873288258060308) (lf 1827031) (lf 1827031)) (node (lf 114852565098911132447113276) (lf 127554489745446) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8117414157133615890572) (lf 10469212184) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 128106595131529) (lf 9150485876150976970798) (lf 128106595131529) (lf 128106595131529)) (node (lf 57731139051561) (lf 1004423677276291154) (lf 57731139051561) (lf 57731139051561)) (node (lf 3293461) (lf 1098999263142838320) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 120958627840056) (lf 1106053)) (node (lf 1237135) (lf 113254932512792) (lf 1237135) (lf 1237135)) (node (lf 1053962173196812426) (lf 119858981978166) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136904835670185) (lf 6789032397843495747592) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1812045835) (lf 3424599) (lf 1812045835) (lf 1812045835)) (node (lf 129205167055019) (lf 113260167282716) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206034056095482002) (lf 954873077803089992) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926084186161) (lf 8707610877302113878028) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 9731956877) (lf 3506559) (lf 9731956877) (lf 9731956877)) (node (lf 135801968418983) (lf 837761894768394280) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817045) (lf 9298239996915272777818) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577781943) (lf 8560136008302017871892) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 7822176171160722800656) (lf 10537361555) (lf 10537361555)) (node (lf 97926681115943860034904130) (lf 954876376337989676) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990885) (lf 115455096930352) (lf 1990885) (lf 1990885)) (node (lf 1056863) (lf 8707709972986590625834) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630683653) (lf 3244337) (lf 9003056046445689634876) (lf 4630683653)) (node (lf 1843361) (lf 14630469656) (lf 1843361) (lf 1843361)) (node (lf 61028197556295) (lf 119860189937736) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726059) (lf 8707628889501600137224) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 3539297) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 954848888547278876) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510330785941) (lf 9150666034429723279432) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852679219) (lf 9395634188) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 900812289283219496) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475176) (lf 9298239969427482083368) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718556749) (lf 1004423672310235144) (lf 68725718556749) (lf 68725718556749)) (node (lf 136905708437688) (lf 127553281785876) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 51131384569877) (lf 1134986279256424464) (lf 51131384569877) (lf 51131384569877)) (node (lf 56630151012359) (lf 1080987063388209196) (lf 56630151012359) (lf 56630151012359)) (node (lf 15638241477) (lf 1062972119954849848) (lf 15638241477) (lf 15638241477)) (node (lf 8658067553) (lf 12348489776) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 8560280149878373056580) (lf 4765048839)) (node (lf 127005338443943) (lf 123151745384472) (lf 127005338443943) (lf 127005338443943)) (node (lf 16175079631) (lf 123159127523406) (lf 16175079631) (lf 16175079631)) (node (lf 110016824881924623630630988) (lf 103363220307976) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 85771571798148) (lf 3342701) (lf 85771571798148) (lf 85771571798148)) (node (lf 62125695688749) (lf 8265123215508996046876) (lf 62125695688749) (lf 62125695688749)) (node (lf 47834326425623) (lf 1008926169741606988) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329415253) (lf 7453367388276404027404) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 954848892909928580) (lf 14227767363) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126003273486450842) (lf 14227767340) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1008927827197329564) (lf 1099000914021089292) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16846315707) (lf 1098969576328527910) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914654638221) (lf 7822320286348798918672) (lf 103914654638221) (lf 103914654638221)) (node (lf 57729259987013) (lf 138550143057966) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 13288333382) (lf 15638257863) (lf 15638257863)) (node (lf 3293449) (lf 1044946171204288560) (lf 3293449) (lf 3293449)))) (node (node (node (lf 22541666230281) (lf 3391821) (lf 129756465823826) (lf 22541666230281)) (node (lf 89464347826477860678582280) (lf 7379454319987958022172) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 63228026216531) (lf 138553095848026) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584210991) (lf 8707908112678497615880) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706439) (lf 3506553) (lf 13892706439) (lf 13892706439)) (node (lf 102266796662930) (lf 95668786282536) (lf 102266796662930) (lf 102266796662930)) (node (lf 67626072629275) (lf 8265105231896812109908) (lf 67626072629275) (lf 67626072629275)) (node (lf 1117027414004498644) (lf 8707908114877520871436) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 31337759301653) (lf 900799095143333904) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685090977) (lf 1080966172666970156) (lf 12685090977) (lf 12685090977)) (node (lf 1585320401457348640) (lf 1099000914557960212) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 139105067245757) (lf 9003056034351061729318) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 221207) (lf 1080949679992307736) (lf 221207) (lf 221207)) (node (lf 50033081294923) (lf 1080959575597350958) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500509225) (lf 14967079004) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424537) (lf 8707709977384637136946) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 8707908139066776682552) (lf 1138823)) (node (lf 1318945) (lf 123151745122328) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 138550679928886) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150634525732254580904) (lf 8707493781512778776584) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5033385995) (lf 3490139) (lf 5033385995) (lf 5033385995)) (node (lf 128655344099466) (lf 131951865233436) (lf 128655344099466) (lf 128655344099466)) (node (lf 51132995624981) (lf 1080973869248512072) (lf 51132995624981) (lf 51132995624981)) (node (lf 13577312605488510992432) (lf 6936741460621285212172) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715081) (lf 9663963152) (lf 10805715081) (lf 10805715081)) (node (lf 1107986675685179542) (lf 8043681228427855724584) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51133398294605) (lf 1004384089891045384) (lf 51133398294605) (lf 51133398294605)) (node (lf 66528440393833) (lf 107762072190996) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550627475) (lf 783705503087034384) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115943859833552900) (lf 1117005965339246636) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 120952655151152) (lf 1990891) (lf 1990891)) (node (lf 974959) (lf 8560181056392919564330) (lf 974959) (lf 974959)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 8707755023276515573828) (lf 13221568645)) (node (lf 15369314437) (lf 16912449560) (lf 15369314437) (lf 15369314437)) (node (lf 12322920488879339913230) (lf 138551887888456) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846250155) (lf 882780298319101960) (lf 16846250155) (lf 16846250155))) (node (node (lf 42333143965709) (lf 3260771) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122137102) (lf 1080949679992700956) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134705007206597) (lf 981897974504865868) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896691) (lf 1098955282677366796) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161240211) (lf 107214597963820) (lf 14161240211) (lf 14161240211)) (node (lf 67623924949035) (lf 95662612267052) (lf 67623924949035) (lf 67623924949035)) (node (lf 105181121531399715726983244) (lf 1004384090159480844) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8389615731) (lf 9003001981259928535060) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280084) (lf 102264245534736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821732469624815622) (lf 1135043453861691436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941733) (lf 1062952873400721468) (lf 1941733) (lf 1941733)) (node (lf 3162371) (lf 1062952873400696880) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 9003056050843736145988) (lf 13355786375)) (node (lf 1035927981531660455) (lf 1080977167783411736) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 15101141137) (lf 117661971955796) (lf 15101141137) (lf 15101141137)) (node (lf 139104396091627) (lf 8560172030501967134728) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3154255887) (lf 3457393) (lf 3154255887) (lf 3154255887)) (node (lf 26941055115281) (lf 9298167905236374257692) (lf 26941055115281) (lf 26941055115281)) (node (lf 118211661586583) (lf 1080987063388209228) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724918087124272316500) (lf 8707745985290935238668) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 116558702747780) (lf 16107044899) (lf 116558702747780) (lf 116558702747780)) (node (lf 33539064438813) (lf 16107044908) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135030266232471708) (lf 1004400583371014164) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9298289549712696230074) (lf 8560136018197622521894) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572181645) (lf 981863889644388368) (lf 121506572181645) (lf 121506572181645)) (node (lf 1477237857281687620) (lf 7379535394676855488558) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16577781959) (lf 13556768842) (lf 16577781959) (lf 16577781959)) (node (lf 3293453) (lf 990907372917112880) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760605864921497911300) (lf 3440975) (lf 9003056058540317540434) (lf 79791760605864921497911300)) (node (lf 15637749927) (lf 1008892084880769052) (lf 15637749927) (lf 15637749927)) (node (lf 102158438002440724053245970) (lf 136355548954736) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194319) (lf 666609713886167052) (lf 16175194319) (lf 16175194319))) (node (node (lf 9346855575561) (lf 3375485) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089973376620322962) (lf 9150368779262130241576) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003542139091) (lf 9150566961834990714964) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121147479) (lf 8707610881700160389140) (lf 8121147479) (lf 8121147479))) (node (node (lf 84626873552489231146975240) (lf 6198808649475800924176) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1540256) (lf 954873077803057196) (lf 1540256) (lf 1540256)) (node (lf 15101304993) (lf 1004423674323501094) (lf 15101304993) (lf 15101304993)) (node (lf 139104664527069) (lf 11408900138) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 516119) (lf 783718697226534936) (lf 516119) (lf 516119)) (node (lf 50033081278475) (lf 8043735274921919152174) (lf 50033081278475) (lf 50033081278475)) (node (lf 108807751488355205353373736) (lf 15838576735) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3375389) (lf 115460666966066) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597587) (lf 3440941) (lf 8560172059089269456956) (lf 1597587)) (node (lf 2214797329) (lf 900815587817930776) (lf 2214797329) (lf 2214797329)) (node (lf 59929625468997) (lf 116560715481146) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255283307) (lf 6789149491433807593480) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476770955) (lf 3277149) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416811) (lf 900805692481929244) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327672045637) (lf 8855365006862502707272) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192107241) (lf 8560054939110678544396) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1812111379) (lf 123158389325848) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136297) (lf 954855485617045544) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398229021) (lf 1004410478170505224) (lf 51133398229021) (lf 51133398229021)) (node (lf 13872528070710259515448) (lf 9002893894868871446548) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698373275) (lf 900799095143497744) (lf 14698373275) (lf 14698373275)) (node (lf 1026930679425286276) (lf 1117009263874179116) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315726437) (lf 134155384815664) (lf 7315726437) (lf 7315726437)) (node (lf 2056431) (lf 134151828045866) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1220741) (lf 3326265) (lf 115461874925636) (lf 1220741)) (node (lf 1867908) (lf 1135007169977434136) (lf 1867908) (lf 1867908)) (node (lf 16040714439) (lf 14630469708) (lf 16040714439) (lf 16040714439)) (node (lf 68727060930667) (lf 1044909887320358920) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 81000834017453136196747268) (lf 3211625) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131403384971407) (lf 8265069172313467502620) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269653364932) (lf 1135020364117164108) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880275) (lf 8560117989505461846028) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944596496403) (lf 136352529055788) (lf 15944596496403) (lf 15944596496403)) (node (lf 94905178124558541550600218) (lf 1080959575597105196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766869) (lf 1004413776973873164) (lf 139103053766869) (lf 139103053766869)) (node (lf 8255332411) (lf 93469628776486) (lf 8255332411) (lf 8255332411))) (node (node (lf 86322065875085) (lf 116557896908816) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023109831) (lf 11677564974) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449944167) (lf 1004418178778546244) (lf 7449944167) (lf 7449944167)) (node (lf 3252619) (lf 990899676335603760) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355901063) (lf 3260743) (lf 120959835799626) (lf 13355901063)) (node (lf 1384489) (lf 1080983764853276696) (lf 1384489) (lf 1384489)) (node (lf 123159128375440) (lf 136353669906516) (lf 123159128375440) (lf 123159128375440)) (node (lf 131957302051044) (lf 111059801817096) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5301985295) (lf 3178869) (lf 5301985295) (lf 5301985295)) (node (lf 11215841098488869093392) (lf 837761893560320040) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 999917328870719638) (lf 1135039055815114828) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664576213) (lf 8117477196528920117260) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3691192343) (lf 16643981379) (lf 3691192343) (lf 3691192343)) (node (lf 12685107357) (lf 100060658843692) (lf 12685107357) (lf 12685107357)) (node (lf 778327) (lf 1004413777510744084) (lf 778327) (lf 778327)) (node (lf 68727329366077) (lf 8707745999584586399782) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117288054694580748428) (lf 8855364976076177129488) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15638012103) (lf 7896107279136445759534) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 1062972121162809418) (lf 1908841) (lf 1908841)) (node (lf 3440913) (lf 15838576688) (lf 3440913) (lf 3440913)))) (node (node (node (lf 92918464454789) (lf 3162451) (lf 129757942218856) (lf 92918464454789)) (node (lf 15637881001) (lf 7379481341585722294300) (lf 15637881001) (lf 15637881001)) (node (lf 133605361361107) (lf 9150485880549023481910) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040911055) (lf 81373255860236) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175837705) (lf 3473789) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407855638) (lf 11274911784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855819) (lf 9150666041026793046100) (lf 138003407855819) (lf 138003407855819)) (node (lf 7986667575) (lf 9932505108) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345582600) (lf 7379400270195359711248) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 614467) (lf 1135017065582231596) (lf 614467) (lf 614467)) (node (lf 876647) (lf 11409285162) (lf 876647) (lf 876647)) (node (lf 1139548161054703836) (lf 1098971775351783466) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 86441664369572614215221262) (lf 954855485616750616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291179273090748661770) (lf 9298140893534214635566) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835915945) (lf 1062970465587028060) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522845) (lf 103366441533496) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 548869) (lf 3522847) (lf 8707755016679445807160) (lf 548869)) (node (lf 1269911) (lf 100059182366744) (lf 1269911) (lf 1269911)) (node (lf 1053962173398212802) (lf 113261912113206) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136905372803273) (lf 5460866824533992112136) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 900812294115631238) (lf 3391829) (lf 9003074078436385194076) (lf 900812294115631238)) (node (lf 32438747504683) (lf 102265050841116) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043744303020015894674) (lf 927843783054819386) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856946281) (lf 6789149493632830849036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035244966473436872712) (lf 3408255) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 101717107859607) (lf 136350717116456) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 9298167937122211463254) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577880279) (lf 97866467393556) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 92368640737296) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 131948912148524) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 122608700391472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056891) (lf 7453331375972059414570) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 120958896275516) (lf 4630585349)) (node (lf 15100813469) (lf 622616) (lf 15100813469) (lf 15100813469)) (node (lf 12249124504285601153036) (lf 13422395464) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040960235) (lf 765686706665242632) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624369291) (lf 3473761) (lf 13624369291) (lf 13624369291)) (node (lf 59927477755949) (lf 8855337961075482624028) (lf 59927477755949) (lf 59927477755949)) (node (lf 12544308438262509764628) (lf 8265105225299742343240) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1990771) (lf 882782497342357516) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 13087506460) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 8265096200508301541416) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057741) (lf 9127583752) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905641238713) (lf 8117513229723985657876) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537051025421) (lf 1008885487811002384) (lf 33537051025421) (lf 33537051025421)) (node (lf 43435608825863) (lf 1008926169741606956) (lf 43435608825863) (lf 43435608825863)) (node (lf 7852564549) (lf 12348547128) (lf 7852564549) (lf 7852564549)) (node (lf 137455464202462) (lf 1062947375842476080) (lf 137455464202462) (lf 137455464202462)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 127556503011396) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 1135017065582231576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15101190345) (lf 116562057658446) (lf 15101190345) (lf 15101190345)) (node (lf 62129722466349) (lf 101164197019656) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 79174300680324) (lf 3195245) (lf 79174300680324) (lf 79174300680324)) (node (lf 130853629116558) (lf 9298113862040845713436) (lf 130853629116558) (lf 130853629116558)) (node (lf 1098999269653250196) (lf 981902372551442508) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9224480056519836713138) (lf 103363488743436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670547) (lf 13422362691) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001394393259) (lf 13422362668) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218653) (lf 1004423672578670604) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599003) (lf 11140464678) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730843) (lf 136349106503696) (lf 121508719730843) (lf 121508719730843)) (node (lf 8486466154191170060422) (lf 123156980039726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 1062957271447494724) (lf 6912794663) (lf 6912794663)) (node (lf 3383707) (lf 1098987168514752560) (lf 3383707) (lf 3383707)))) (node (node (node (lf 22541129293831) (lf 3162443) (lf 8707908148962381332554) (lf 22541129293831)) (node (lf 57727649128457) (lf 756690502258327580) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 123159932829786) (lf 1728595) (lf 1728595)) (node (lf 7584211051) (lf 127552476479496) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222795) (lf 3408249) (lf 11745222795) (lf 11745222795)) (node (lf 11289920813158002606098) (lf 1080956277062205480) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398278219) (lf 8265105228598277226574) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298276040563618513108) (lf 134149814779916) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429642887) (lf 138551552344140) (lf 14429642887) (lf 14429642887)) (node (lf 516155) (lf 900822184887795756) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 1004423673115541524) (lf 1827023) (lf 1827023)) (node (lf 114852675792886373586534460) (lf 129753513033766) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270363) (lf 900805692213133336) (lf 270363) (lf 270363)) (node (lf 15638012041) (lf 9298059828740921819182) (lf 15638012041) (lf 15638012041)) (node (lf 66528037642313) (lf 1062972121699680338) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326229) (lf 1062977062656868400) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 127555697705016) (lf 1138821)) (node (lf 1826967) (lf 116553870049304) (lf 1826967) (lf 1826967)) (node (lf 8634058124478159274122) (lf 123157516910646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9150666052579048063176) (lf 6936606350433440595976) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2885787659) (lf 3359067) (lf 2885787659) (lf 2885787659)) (node (lf 102266259726474) (lf 116558702215196) (lf 102266259726474) (lf 102266259726474)) (node (lf 1744981) (lf 963880277192048712) (lf 1744981) (lf 1744981)) (node (lf 70926084153393) (lf 9002758782482003574796) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 88520417976457) (lf 3539327) (lf 88520417976457) (lf 88520417976457)) (node (lf 828762948696850582) (lf 900812289551695912) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332555817037) (lf 9298240000213807661152) (lf 53332555817037) (lf 53332555817037)) (node (lf 16577650871) (lf 8707709960891962720276) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 8264898028930557345808) (lf 10537361547) (lf 10537361547)) (node (lf 97926090784102505085681668) (lf 963883575726948396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876163) (lf 122609640030256) (lf 1876163) (lf 1876163)) (node (lf 1007735) (lf 107763548586026) (lf 1007735) (lf 1007735)))) (node (node (node (lf 9463472261) (lf 3309873) (lf 9003074060844199149628) (lf 9463472261)) (node (lf 319523) (lf 15033171992) (lf 319523) (lf 319523)) (node (lf 43435743043599) (lf 123158724870216) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 801715503818473480) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143932939) (lf 3162467) (lf 42333143932939) (lf 42333143932939)) (node (lf 1433647) (lf 963856087936237596) (lf 1433647) (lf 1433647)) (node (lf 134704470319301) (lf 9298239987019668127816) (lf 134704470319301) (lf 134704470319301)) (node (lf 8255332435) (lf 990868890009862156) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013723795) (lf 360483) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 11677319212) (lf 1531963) (lf 1531963)) (node (lf 51132995575837) (lf 1044909887320743944) (lf 51132995575837) (lf 51132995575837)) (node (lf 136905708339384) (lf 129752305074196) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 51131384569869) (lf 95667175669776) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217821735768226848834) (lf 1117015860944044076) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1908965) (lf 909830485197799484) (lf 1908965) (lf 1908965)) (node (lf 8658034801) (lf 1044936275599491120) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 8707854102468317904964) (lf 9597689991)) (node (lf 100617059360903) (lf 136347495530520) (lf 100617059360903) (lf 100617059360903)) (node (lf 15101190289) (lf 131955220676686) (lf 15101190289) (lf 15101190289)) (node (lf 110016824881924623630630956) (lf 8560136001704948105224) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 26941189333009) (lf 8855419025868775440412) (lf 26941189333009) (lf 26941189333009)) (node (lf 12618104422856248672278) (lf 1080983764853276748) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727597867109) (lf 107761535320076) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 116558702747794) (lf 15033172003) (lf 116558702747794) (lf 116558702747794)) (node (lf 1126003273486385306) (lf 14362001452) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9298167940976811344028) (lf 1004393986301149204) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16846250203) (lf 101166210285606) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682637) (lf 8855337954478412857360) (lf 121506840682637) (lf 121506840682637)) (node (lf 40136939708425) (lf 6863008546213539004462) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 14966898758) (lf 15638257831) (lf 15638257831)) (node (lf 3326217) (lf 1062960569982206000) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133852274697) (lf 3457357) (lf 134154512400466) (lf 40133852274697)) (node (lf 10920940896786848227336) (lf 7822176177757792567324) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 50033618214931) (lf 131956428636256) (lf 50033618214931) (lf 50033618214931)) (node (lf 7449731119) (lf 9003056017858387312648) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 3539321) (lf 13892968591) (lf 13892968591)) (node (lf 133053390700723) (lf 7379481348182792060968) (lf 133053390700723) (lf 133053390700723)) (node (lf 104576584825608357357961242) (lf 8855401042256591503444) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1135041812513980628) (lf 9003056020057410568204) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 31337759301641) (lf 79169937670160) (lf 31337759301641) (lf 31337759301641)) (node (lf 12617973920) (lf 1116994970222805036) (lf 12617973920) (lf 12617973920)) (node (lf 12987084341976450695200) (lf 1004410480183771174) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067180253) (lf 9003074048749571244070) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221199) (lf 1116978477548142616) (lf 221199) (lf 221199)) (node (lf 43435877294091) (lf 1116988373153185838) (lf 43435877294091) (lf 43435877294091)) (node (lf 108807456308923179341512744) (lf 15570108511) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473689) (lf 107764085456946) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 9003074058645175894072) (lf 1204359)) (node (lf 2214830105) (lf 136347495268376) (lf 2214830105) (lf 2214830105)) (node (lf 59929625469003) (lf 109963645616186) (lf 59929625469003) (lf 59929625469003)) (node (lf 9150666052579047833768) (lf 9002641686692668473352) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5033517067) (lf 3539291) (lf 5033517067) (lf 5033517067)) (node (lf 1053944579064422538) (lf 136349911810076) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327135158341) (lf 1135017065582264392) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577380161132323242032) (lf 7231889365801174908940) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 720655664502898824) (lf 9664225296) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1107986125593821334) (lf 8265042157312772997160) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718605909) (lf 1004396184519131144) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926621122665) (lf 8117450179329202356244) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698111123) (lf 9664036880) (lf 14698111123) (lf 14698111123)) (node (lf 117111478853765) (lf 981901273039798316) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 122610311200816) (lf 1990851) (lf 1990851)) (node (lf 909407) (lf 120957688315946) (lf 909407) (lf 909407)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 111063828348996) (lf 10000375941)) (node (lf 1376388) (lf 900819985864507416) (lf 1376388) (lf 1376388)) (node (lf 13893198023) (lf 13825065036) (lf 13893198023) (lf 13893198023)) (node (lf 15772246187) (lf 909801896485978120) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217707533) (lf 3309923) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943849737030778894) (lf 1134992876326453276) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510330671253) (lf 1008919572671742028) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846332147) (lf 6789203536828359393292) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161436819) (lf 109955994976291) (lf 14161436819) (lf 14161436819)) (node (lf 67623924949019) (lf 954858784151683116) (lf 67623924949019) (lf 67623924949019)) (node (lf 123709890978005) (lf 1004400582834143244) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615723) (lf 8707908119275567382548) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663781805736280076) (lf 109960827043856) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768159698950) (lf 100067235512366) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547845) (lf 1062952873400983612) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 909834881834975280) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 9003074065242245660740) (lf 11208351879)) (node (lf 1035923583082487942) (lf 1117005965339246616) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16174882961) (lf 119860995244116) (lf 16174882961) (lf 16174882961)) (node (lf 139104396091621) (lf 8707745983091911983112) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301739535) (lf 3482023) (lf 5301739535) (lf 5301739535)) (node (lf 62125695672361) (lf 783718697226567720) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804116164759) (lf 1117015860944044108) (lf 135804116164759) (lf 135804116164759)) (node (lf 13724936101522781798484) (lf 9002893890470824935436) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 16643981356) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 882786897200971796) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 8707709970787567370278) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730837) (lf 1008885487811264528) (lf 121508719730837) (lf 121508719730837)) (node (lf 1477220814650114056) (lf 900815588086579246) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16577781927) (lf 14966931530) (lf 16577781927) (lf 16577781927)) (node (lf 3326221) (lf 1098993765584617520) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605869319544422404) (lf 3457359) (lf 127558113624156) (lf 79791760605869319544422404)) (node (lf 101716168335497) (lf 1080949679992438812) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020455122562727954) (lf 138554572243056) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194287) (lf 6789068428839538032652) (lf 16175194287) (lf 16175194287))) (node (node (lf 26939175854093) (lf 3391869) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499191) (lf 100066832859176) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 8855446078252865290324) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121147447) (lf 765693303735009300) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330320810210796666888) (lf 702640709660016656) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1507488) (lf 1008916274136809516) (lf 1507488) (lf 1507488)) (node (lf 123709958095008) (lf 1004410480452206634) (lf 123709958095008) (lf 123709958095008)) (node (lf 139104664527037) (lf 990885382684278826) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 778263) (lf 11274616856) (lf 778263) (lf 778263)) (node (lf 58829979607051) (lf 8265096203806836424750) (lf 58829979607051) (lf 58829979607051)) (node (lf 136905372803303) (lf 15839518828) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391773) (lf 120958225186866) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 873778601320824964) (lf 3506477) (lf 8707746011679214305340) (lf 873778601320824964)) (node (lf 6509830169) (lf 95662612267032) (lf 6509830169) (lf 6509830169)) (node (lf 51132458639373) (lf 119859250413626) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742795) (lf 6936723444023752441864) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624254603) (lf 3318163) (lf 13624254603) (lf 13624254603)) (node (lf 33538124898317) (lf 7822320292945868685340) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995510293) (lf 8043735289215570313288) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175194349) (lf 8707628891700623392780) (lf 16175194349) (lf 16175194349))) (node (node (lf 3422724115) (lf 136352529055768) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 1008898681950797864) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 891787499385962504) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872528070710259417144) (lf 108861583835156) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8043618171440365453450) (lf 79169937834000) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026937276495052932) (lf 1135023662652096556) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 1004410480989077554) (lf 7852597349) (lf 7852597349)) (node (lf 2056415) (lf 8707908131370195288106) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 8117513256112264724548) (lf 13221666949)) (node (lf 1368103) (lf 109956263641112) (lf 1368103) (lf 1368103)) (node (lf 13893165199) (lf 15033172044) (lf 13893165199) (lf 13893165199)) (node (lf 59930564993069) (lf 1062924286098276360) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 86321394720907) (lf 3228009) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384938639) (lf 8043735265026314502172) (lf 131403384938639) (lf 131403384938639)) (node (lf 990909030104334484) (lf 981901273039798348) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880243) (lf 8707691942095406694412) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944596496389) (lf 13087653934) (lf 15944596496389) (lf 15944596496389)) (node (lf 103916399648939) (lf 1116988373152940076) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733455517) (lf 1004418175020449804) (lf 121510733455517) (lf 121510733455517)) (node (lf 8255266875) (lf 8707628905994274553894) (lf 8255266875) (lf 8255266875))) (node (node (lf 103914386186389) (lf 117657408552976) (lf 103914386186389) (lf 103914386186389)) (node (lf 118211393151111) (lf 113261375242286) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986815079) (lf 13154115652) (lf 7986815079) (lf 7986815079)) (node (lf 3285391) (lf 1044942872669356080) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 127556905664586) (lf 13356032135)) (node (lf 26940786663433) (lf 1117012562409111576) (lf 26940786663433) (lf 26940786663433)) (node (lf 131955221397648) (lf 138552693194836) (lf 131955221397648) (lf 131955221397648)) (node (lf 138554573168874) (lf 8560199052099731406856) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 9731956875) (lf 3277173) (lf 9731956875) (lf 9731956875)) (node (lf 91882494582086001678942224) (lf 900812289283031080) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1108007568553951382) (lf 7896161339924160348238) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104933028069) (lf 8707773006888699510796) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838675991) (lf 16644595832) (lf 5838675991) (lf 5838675991)) (node (lf 16980091067) (lf 927841584031383596) (lf 16980091067) (lf 16980091067)) (node (lf 778319) (lf 1004418175557320724) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419804) (lf 9002893904764476096550) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117414157133615939732) (lf 9298113855443775946768) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13490512009) (lf 8043681231726390607918) (lf 13490512009) (lf 13490512009)) (node (lf 66528037642343) (lf 1099000918181838922) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457297) (lf 16375513136) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110512261111941) (lf 3195219) (lf 134155988795496) (lf 110512261111941)) (node (lf 15637749897) (lf 783712102170083356) (lf 15637749897) (lf 15637749897)) (node (lf 133605361377491) (lf 981884780365316150) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911023) (lf 8117234002149041668108) (lf 16040911023) (lf 16040911023))) (node (node (lf 26940249612297) (lf 3506557) (lf 26940249612297) (lf 26940249612297)) (node (lf 93696104730989123407757334) (lf 116559507521576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410684874907) (lf 9298239993616737894484) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130803) (lf 990873288056373268) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269787) (lf 7822122127965194256400) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 113254932774956) (lf 680003) (lf 680003)) (node (lf 942183) (lf 14966669354) (lf 942183) (lf 942183)) (node (lf 1139548161054703804) (lf 97867943788586) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1319067) (lf 1008898681950502936) (lf 1319067) (lf 1319067)) (node (lf 99740291233316286277107722) (lf 9298239972726016966702) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136905372803301) (lf 1062972122370768988) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359007) (lf 8707709980683172020280) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p31361 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaac7fe50ed883e104488250e98b1e1634247849721d9219e3bd865e815743dc021808b0b72404c2cd85bb20020de488390e121be212c42787b70f7a22bc43387d3201202a404f8f811d7608c4310802b054602ec2c380f30b8202ac1ef9004a1bf0de41c6848f21bd219e30f80430b76400488383790116006400a85b92026166c43388af07fa10ac88e90050b820f342c390e90462446c7c08ffd0eba027432982ab1d7544762c7858907be0f1288dc23104663e0487c8feaa1d30de404580190b36163c2c688c511921edc3de8867109e0ffc1c684e5091e125c8744475918a23c445741298c3e194203dc4152011010e021858f0066007c2da90110b7640042dc90130b36162c88e8ebb084200ac88f807b01e604a442687bb046e20ac12e82731e9e3eb415482df055e0ac41498f8082530de486e83951e12125c096900a80f716ec800802b0b6a4044210811906f200cc2dc90130b3601ec784812b025a3fac80586ad092e0e54425884d0f6e1eec43e88bd08ea132488d858f0b120f2c1e683c7200901ee2dd90010b6a40442108379006616e4809859b21ba21343dd88bd224204a403d5121806608da88fc5b521ca404288ec033222d446e03d823682530f2c041407b84ba09cc2f785c31e9d010e02185bb200200ac75d800d222d010e0298f4f00aa4014028804f001a16e4809858b1b5616ec80083cd0b6a404403d8f8100863aec1498295055e446c7fe911d0426064404480f31f5a0984094511d801a043c063511b80a2013c006911122330d14109404380f63e040298f4f0b7640042da901100aa40141e685c106f6010c00b859b08420e4442587b710ae0ecc215911905523eb288cc5b52022108411785b92026163c2c591150c3e102c80451158b360e4442587b7115e16d48088587222a1ab43ae8feb21f23ff203dc5bb200216d4808862100aa40141e6837b001a16e4809859b00f63ff4150875d222a108475d91178222031a88ac3910ca6444e427910b91c6232203dc0531e9e16ec80085b52022188402a9005079a08bc1bd859b221e01ec75d8421011e0e4442587b7102a442c144407b80a63d3c028804f002e00342c78dab2222084c0e180c30de201ec7d6826115bd44460e6810f0185443e14e8faca21b16ec800510b85623eb2884c58b0525439e8738814a1c30f2c870510788261084882d009013e3aea881c40b220310ac21b90050b8201241d950ffa01a13cc80550fb85ca08cc2cd858f0b121ab42c385c10b8640147a7805f079243ec12c90fd8e1e05a418950fb84e6391c7d680fd055202ea87cc58d21eb0cfc17950eb854643da870d0e121d64022870d0f321c243d442587b710ce0de42c4808b003600541e69005078a10ac1fe861f21ef16d480850e18056009c87050f5a1ea16e480950f586f2166c1ca848f21ba127424b8f09201a402c87b90f52009438672390e11d7543de00d858d0032122c0cd84890b1200540078dab078a135407482130396054a87ac3cd21e716bc80750eda01613cc24540ab811616ec2d785b52002403c80883790c4202ac75d809f201243cc1c8884b0f6e219c87650f387a6438472350ef90ce439e478884a815716bc80785bb2002162400d801521ce0f3480283c5086e005400785af201e16ec80090e70b12006c1e69005078a10fc05683790b72404c1428019201243bc1ca90dd0156123c784818f02a5439e2da90110c4216ec80083790b5e403c1c8884f0f7a232487350f19c8e03f47d650ef90961edc433808b0c4a43b61fe842b109e1ef446485b520221944342845ea1d7162400d80150b5e403c1e69005086e0f12874c48b2015439e32890e58d163eb2871c015001e020a870c015001e044404150df86f243747848019001e0e341c8849d0056403475d81d5029943762d3802d09460e5286dc49b0242051286cc70f02d2137a86bc21b03fa15bc3ff89051141435639087a6a1a700ec1ce50d18e3e433e3f888ab11d943361018201058e1e8418a50cb8cee0b1a864c36902ba1bdc17f871f106a241447250c78e8e14120aac5af0471053e0aa8011029d022604e80c2810f02240068086917f0e1445f50c58b9e09e4861c3071fff016c12c48c7824e052a45fc6370152102a327cfff04e23d5a094c68b0b3a0a9c3ae82df105620b43dd87bd118e22fc327857d0bdd049e0948127042543061388236a15f13643884809a15e202285fc5670d02111285ec05d003d217e44f885ea17723c443350b98f6e215a000c0050002170c12250af91e222ea437c8d710dd22061c090ae907b23c440a47c58f8a20f23dfc7bf110142de3dd88bca16316b485848598f76216285ac5bb047942ce329886711e22312405c8f3101542c61c083e1073942be2db84bb073d42b640588f3102d42ae3d7871ca15323c4404481991c62062853c5af0b763b4a852c21f0ab201b42b890a38212428645387df91ae1f7a84fc22301820772331c16302ce007a32fc6630b16197a84ec05f04b1426e1ae9099844a0dd20fcc1f903de1cec19e8763107e241447a509782560bc2378c07900fa007a375c6f10b1a1baa84ac2a905363e32849c12b0d760bc20f0c201040e078280cc4212031396e1e683d31cb5424601d839ea11f00dc0a9508d85560a9c1508e90a117422c772841f20f1422e210841d1dc1) (ReplayFast.packedGroup 6 0x149c621519f82f2467645287ed91d61fb28cdc2d505ae271c22b8c74a33314cc6215197825a054a7a6c67705893bce8c88a3322662c1c6198c791de6123c5ab82372272055411c8021006616e42da91951796465c1648f4ca32b463c3dd8c75138e0b5c322806d1c7d3d367a688e11e853bce5199133160e1bac62e8b57046e44e411c8033232a2f2c8cb82c91de63d328cad1950f76271c16a806d1c82128c71a51978b1216bc8c28256a32b1eec4e3806d1c35464e0168392902323ac408483791d620da8c8c03d046d463e33b86a491c31b541c9885311c1463608f81428fcb1f94470518b8b660e7a8c4c6550cae16628c3c19b218d4616029805f07d10afe3d382bf0425460e02f85d90791460607580e7003d45fe874907287270de41c9517d8026163c11d517b8a8615da7accf590936125c78a4f599e4a128c81e4489870e1222779cf5909463bca8bcc0e3219540fe24d903ea2ef1ec42929073043622b40da87fd90921ff28bac7490695403680681b28ae715642b951738b9e18528b8c6730ce216628b7c8a511d323ac47450738ab2086c292856e97d3042408380b501aa035c5f450519e6a414424c9072a2db1e6c3be414386f200b40a19135072512263628488a2d735b46f484991b953f5e7e18f0509323f5a244c137091145a61f484370791459e1c286370b31206e423881aa2cb01041cf5163825a122a242c5630aca12128b0c5d70ba61e9a173c23305cd457e1c3812d091145763a4834c9cc7399424a8e62a2b70e1c24451598b8201242f8807722af23043e6c89f0f99455606a82b4a2a71d241a74ea58c6e02a414a4e9f844a0dba74ac5b904790a861508e911d2a0a747654e91a11a0a6474f42a19d223a941508eb2a12b0a9484a51518b4217c28a7c2c3225319fc33d8598871f0de41c7503187d210f41e44a9d93962a740598b709dd73bac82383d12061439e15190e69dd70f4c1e790589dbb3aec0b98e7c9da331d4635912918f13b367668edd1da2104c7754edd9d9a3b742088ed4a29b0f4c2d08392a29709c4189825a9dbb105c766cedf1dba10747665149907a1f428a3c03d029533763cd872e999f333c66e851119a938967128e3f04c239b28a2c6b70d760d42827c419082a413a8a1c02b227945061188097051544fe37586b9097d44f62d28394a1cf10842d2862106f208c4047802b0516439c1ca4853913e214a899c5bb226544ee2dc86e88fcb227c3f25139807208da89bc039047944d642a87e7908e1f9a899c041047544c62c5858d0ea942762ec909ca25f08b41b9512d845a0dd2895c66d06d60b4c06a82b2a2531eac39c86430a361d8c34b88d191ee23e4468512786c60dd2892c66d0c8a1a5a2b8c5590f6615c2891c22906e9447e2d1875d0ca5446e87087a6a21f0e0c2b385650791443639287a6a20f025c144483191e220c25d8cbb10c8a191c66c4bb1970a190c5d85105807a08ea881c13709190bf61b482fca20316f442650ff8b5e08ea87dc027072143e62d790f7807208ea879c09f081143b60c9818f081106362b28663003e06341094821920a2082875c5590ae206cc874c8a321cb23e43fb50e18e8a1d0c2cc40cd8c5e1a0a064c0c9001e033286fc09f0815404e1938376a01b07bc0825005830e13c27fec66d05a21a627f5c09f081936a63a5847d0a09369e2d4862b0cb922a645588a891931d040c5833a917b1d4442bc6710f4d20562b085450aed1f2e2b187530f4d1f1e11683768f7b1b1409b82f08f77038c114811683cb1ad42cc87010dd9078e0f181ff03c911d62c384750ca51d66251811f028916fe2e3804d076916f647987ca8087010c8794583806e052a1c6c03703a6052a021c0431c8e160c1c6457f8e921e9a1c6c5b5202236a46d385b92026010c72385bb20020f4c2bf838d2012104c30f837d0b360e4442687bb117a213c3de88c921ca166c2f785f50c9a16fc2de87170eb61d643cc89030f8e22842b58c271882114c61f457f804e44321c6c38d0b1e162c2bf837b200a10dc205457f8afe44323dbc0f3018d160e1338fac8b03222c48287e88aff16e4809838d0086391c1e9857f10961edc42b858f0b16440a2bfc59b0b1e162c1c9849d092e43fc206438d8086391c2dc90130b36006404f8ebb004616ec800837907a60e3486f839321da43a4806438da1ee213c3de87d310961edc4578857102a010c72385bb20020f4c1bc809f1d76008c0548f8121d608c404580190b72404c883862121f23fac88090fa81571d6c2118652808744342dc90130156160c021859b0afe403424e90ed21c20e3442587b7102a160475d809d220a3e022c0c0ab0b0616e4809857f201a12742cd804321da43841c6884b0f6e20547fe85b5201216040548f808aff16e480980ab0d56402c02180190b1e16348879009013e43a42798ebb091a00ac26485b920261aac80584f30b0615fc2cd858f0b16101c2158437200a0f341c983af222b42e4425510fa21e104c87b510f80863ff475d809d1f0216e4809859b21c2437c42587b7102a44162da85818b72404c05586ad1fd616142c0804301160064808910f21f3163487c4ffd8b72404c05586ad1fd616142c185810afe010c04580190b36163420a90e10b6a437c808884b0f6e20547fe8f81054643e6145832f05e53ff6015911521f2)) (q (ReplayFast.packedGroup 6 0x190c335826f0d26204c46d40af86da0c6454b8c79065a4664057411b820e456434c40af8d9a2c1c5198073152e085c63c835311a231c42ac87ad2352229445088a30fda218c408888f21ca237c0bd817d02ae07b40fa815f0236056c09f8141036e319462e870f17d2138c1d080af0e6a3ce43b0876304de1aa431d85dd0bd622d463a86650d493ce61a987350ec60aa45ab48d18d9a2c1c63c83531e7228cc54b857711a2053c89e48d180e6085c29b8c6b1886061c39c88d1138e02d40db81090ff71f7c3fd4f39960e435c2f2c9c708b231d41ecc2d716ad0f5e3df8850815f25744ad8c430a561eb405783d907ae1ed42f2842111ba1b543b34be988ce11e4635873909dd234622c844f18ea31443d585eb0c8619ac34888d10ec51b363668c3318f22c1c1ae8b57184a2fa411c8155046e44e42c4858b0b6a00340078033052a43ec79c919514653ce65e58257050e3ce28e0c8df120546fe8d491bd8ec6441e46f88a2a00b469c482d0a1020d1b3651990050d9a31c454b8c3318f2086c29587ad160e2d5c11c8155046e44e42da8033120940166198be9a00a2c1a366ca330f8e2a5c5f48c3318f22c1c1a9836d220e1bac0a78c5d0d9a05048de8f04a20f441c8dec45308aa31d416d89c6a377214c402481b9036201a8dbc15f02f12fa65f491b6a37322d445051b7960e45341bb8229160e28cc4e3806d224238e28dac7c3114146ce03680b3021146c61128376a147088405b90a3235146be0278051042546b63e08804a34316a4308519ba146469a8bdc1fd117145a6082869722b31f8446d48e18b4e23822c3c8cf0b0d45361bb82292192271a779c0d7020d2fa67798be9224243ee583823f16ae43ec1ae823902aa08dc89c858b0b6a003c14a914ca2ab4684638514da2960994713ce0b1c7e0a8c713514b9d623f9c1518f78a287039c1604be9952e28cc8c8912118662c1c8028be9227b31740a08efc97d3085c1b68c3318f22c1c1a9910718e21eb4295823902aa2d5c89c85b5120b46545e591a9114e1f7c46a890518ea115c22489c700da2fa2892c8d50d2d444633b82c2a20f15dc29b844708a631446218c750cd63b4287dc2c905ae0b545e58c7522f2271a875c1370d8a0bca779cef30b3608e286bcb0721930b545ab504f8fda05ea802d19b16ad1fde10d87f6870b0e148b44e91a296095a487c55921ad24361e891589217086c8754909854a3a422b7c7b10add24163d591248157168c05548f9863e432247bc56122f523ce20d904e91e310848a148eb804e453242bc74510ad238e1b5915491af0de489e48ab86f243ea44fc625220d22562ad9004909300bc8884759805a1d62159c36b05650a2e118828a851308c4144440186fa10021d7c37b075d0ed61bd83b485ff0da417f4247845e091a122c22f04890ad61b582b487fb0df41fe42fb86d20bea15bc36b056d0ba611982e887230de41c8439586f20e521d8c37b07610ece1bd83b2876f0dec1db447186fe11c2239c37f08e513c62ad84f08867157c219480190922002422c849108920ee424883a9027212440947f390921fca3f0c8490fc107f645581fc90f322ac43c486591562252423c8ab10c91fc645587f08017211c00547d7908e1f5a3e7c8470f9d20ce42388328f83227c3e047d5913e1f52441c89f1105235646b88d490ef235c43b482591ae2092444c8eb11112236475888c90c723ac43148df91f223da448c8f91121221e47c888690db23e4436484191f2210245ac90511691f0e48287c2911f2414447488b920a222a438c90510e120fe482883e906b241441a48cf919e237a44ec8cf1139226e471889a90d3238c434482d91c620b23e9c8e30fa520ae479882a915f23c445747b591e21ed243ec8f110f91e664858798920f243c3cc4903920e1e6245cc90d0f3122de4848798916b240c3cc4587916a161a459c8b30b0d22c64588586915f22bc2c348079172161a402c8b70b0d07f640281fc9007200c0fe4801900e07f23ffc80103f91f0e3ff81fc80171f0c00547c18f82002a3dcc7b900151ed63da800aa35700fc25b839e86730d9c19c433b86ce0cea19ec367067913be2ad84ee899f157426744d18aba1342218c55f086110d62af843487f70df41fd43ff86fa0ffa1fcc37d07f111de1bf8476a35315642b7456b8ab215aa2b6c5590ad9462e1c0918aa30f158c8c350c78ac6431a848c381212145961c09164a2c70e1c8b151a7844215c28a0c625228143b61c290eca1e70e1487951038d8a440a7f5c3851fd543761bc90dc902b089c40a511d80aa4472464c3671191437e1c290de8b7f0dec2df50d38702434a6d4c5631b51430601e90c0888b159c222439d87020e72280c5630a010e6e1c0839a873f0e041cf439987020e62207c385081d10261c28408880f0e14203448d870e1232243c387090d0f1e1c183c689c7159427144e18aca138226fc56509bd0f261c183c8878b0e0c1e243c187060f021e1c3830785102e1c2840a881b0e14206448b870e122a26dc56509b513762b284dc8aef15842bb45098ac61422282c5630a09140e2b185028a0f158c28351838706460a8d2c5b521ed12161c38484a24f089489350d98aca4362858c03b2161220601f88808fef15642b788a311f21fdc1b3818521ae06dc06780ad022d468e1148376a343) (ReplayFast.packedGroup 6 0xdc4519820306320c94609920102ba14a48d388a711aa1f7c45288370f6602d410c895d12b6466c082806b00ca07bc06880d512162f2c09e86810f6a0b1c45d823f05fe1e5437d86970d3219042f84ffd8a561eb48d44ed1914e23543ef88a110420b6c06a866d1ffa238c132810682fb061439d833c827f18b414840af815e3b44621845918e204fc1a9836306ba05f463c51f58e76413e10f91cc815f271c057904ea3b717748c740af815e3b4451987c7064a304c0ae821d16ae0c642298c43186602dc03791f523b5413e4e3904f18e1473e143833ca09f088409f835306c60d748e78c789da3480c4e3813f23fa089c1b1835d18f230942278ed118a2079c2bb873b18ea310c32187ab23fa04fc1a9850b0a761d8c63588ff10ca3172768d203138e31d4768813f16ae0b345e580af23fa28cc1138377064a304c0ae836318f2310c32187ab0632413c2bb5205911a1342827c13f06c631e41ae8c250e760d4c28581d90ec61eec47d8063209d3b4690189c7188604fc8fe822718ea0d4c1b1844f18a219ac768853b0aed480e63a9201027e0d8c63a8c4318f2190c09f91fd044e2d5c32f80b71d6607642bb520185b22d5a8ffc06f020d47f609f836318f231c4621813f06a60d740becb57184a1cec0be415b82b61a5a8fdc22100de47b62b9919d02f546f63d991bd234d475e01d839a827f47b463891d7089e314409f8c4316ae2a5c05c835304560d7c6128a33042e15dc0c2850b0a7206dc63587f5111e31728f6c13f152e086c5ab835306be30940c28c430a5202e48f651f18a5202e436651e185820b1c33d8294a3af475c63a91f118e22a5c5ab89c7016602bc3e38a3306320c948f0815d1825475e09f91f118e22d5c621864723ae47e63bd91f7845a15da8fac17b23e71fb43ee51f1827e271c54b8b57016608641a98c430a520d7c61291ef830a47b60db91eba1ca228c2b651e9a14215ca8f3c8210fb1479629c857698bb1d041f684f08f17037421a43ad8a561e2a09fcc79152e02bc1a98c5d18e22d5c1b291e518ea28cc09f89c704520ddc18c8325182605741d64c658ea614221d6ca9718f231c429587ad043631948d48c43179622948e680e3106e1e3c865823f05fd04fe1a980b30a561eb410d895d12b646a445190e510da237c0dd813f1886192c21483ad0b4e1d9a8f2c3530a5619143d6821b12ba256c8d488a3114e439443688df11aa1d8c3b387910d22167c62180b908520eb401681ba8f17086c16c80b3234e1e2c45381ef0fbe0412632c45708a230cc6288a9718f231c4295821b0f5a46a44508871188619bc06e8433086a0fac1f683a318d631943a9819d23c7142428384790aa9435e33590d698bb2a5c0578c4318ba2d5c05c87c706320c945198c1302ba11644e391e1842e114c8ed8c330fba01bc82751df80220bc28eec0370189476e229844d1866314403791d981ae040262ecc4318f231d432180af06a6197c1b2822d06ee0c9462e91d798862a5c5ab80b9138e032416c8eb298bb310c3218a97089e31448aa8c6b0ea6067462e85070a0a22fc3de835098bb28cc54b853718ba053c0a08f2ea2ab190c3d58533030e1ce41f6876322aa13c2480c7630ffb1ff448051d5836e474e3fd810482fb05f48e643ad8f5a086c29591a91146237c43690e5114221c405c864b239a10a40db81bb084e1d9c3c887370e721cd40f781810306128c36a88dd217622bc3da8401075a10d2029c05304ad47461498350a39f2d5c612873b188647363d685270c9646fa8e5c5b3073147260af817aa38f16d411c51c58326141a8e1c5d9078d46ce39c84f0a2ab219447f478b843645520fcc73b0ec607e447a882105651a6e0ce87530a0d1a5634d878b0d2905f610f8a32815f02bc1b1817ca333038c16245478a8e09aa8cac033047545568d390e9036d44f60718f4ca1af035c219417d952e05f463890d702fa31c454b913d015d45360c281b6a27b086c2b6821b06a6228c872835f16ae30940c281b70172310a86bc52918853f86017809f01951b360db85e5a1d246a21ecc7470a0d05f654b80af02fa08b447b8c5d0a5e310a19dc22b0aed05f62f28a97146630cc0be8087138e2c1c03980af0676435c71d433b94662a5c2a1833a82fb08ac5838073015e0d4c366817d08b231d42f583d91c763f8487dc03321fd05f610b85430a7231746358141030e05f40da87eba1ca1faa366c31906ed17960578b07045a28cc54b845511ee0cee0a78c5d0282271c54b8c43016a2d5c06482d51ce9056e5f48572815f056c63c915502b6142c057826b844e15da0adc0af044a31e40ad8c710f5a28cc10f86cd2352228c46f88a1107e229440887ed160e01cc057835306ba2d5c612873b0ec60ddc5198b0706320cb40bd815703da057c19d833d18ca0b9414e870f04d608fc18b415b815e1b345838a3300e60f2c1bb83190bca056c0438e3b2266151471a8c5d0716310a0adc6cd160e28cc039815b18f117965ab82d50bc93f5e23484ee9e7346a45f4c8a911b123468ac8106815f2a5c63c9199015d204e43887d8815f2c1c5198a97042e02bc63c914d102631c43d691a9114e1f7c1bb8229138e46cc5ab48638d020b12409c0af0f8d1aa633782b48d2721c421a426f81c602120facf591fad056e22c844f18ea314462187ab0bd6))) (q (q (ReplayFast.packedGroup 6 0x4bb605380a9069d492e387924aa5d7162c2c48437078a4ba600a840aa167024430f841b21660ff2973c24505be20b6416880ca5cb00dc0a992e38032032a970c019018d4b7e3ba92838b621bba419c2d30489201e2d8928281270ba44198806809708bc049804b00154b762c585950dcd4b6e2738476a5b31ed43f152d78c42194296ac015018d4a6e017929aa5a70044968c01901894b3e1ca92cda2261942055c62101554b2e03a91570bdd4b2645d85eea58f17042f752c58d72456a961c0270726440403a514190be201240dc62510364502960c589226d4afe12d92bd801a08f295dc5910cc14ae62c88658829b075c0a650cfa19e05e295bc5b10eea1b9a8c6c4a323194ad638c80aea5671964958c5950dd14abe024817300ed4ab604780baa5570b648b452a98d1617ba953c59108154a963df885ca547157c06e81fca543176402f825aa53f181c394529d802a096a94dc0832533005406243af8b820eba94bc4f31fd54a5602a83c6a12316dc25a9090a52718ac32c5291806a0e72947c68b0ca14a3635d82eea51716d489b4bcb979602f2944c08f01794a1e00c8150a50b16ac37652838d721dd43775281813a0a3a1dac3d10b8201241da527f825a05421f2c03507ca0e7293ec5b7006a0e7a8b1c6b922c549ee01985b90475489e3369226a4f30d9c39d88b48903164c1e2848109c51b0e30486a48d7f1b0c35f47638e761d8a93bc5b721a549d636e86e5225149ce316865892bf03744af52718f421a92910c22101ae48842b950bd842604c485e526f843e49b60bc87ed114a15ca935c19d0ea61412934c7ad0a2246a2933c2191142229c3e187df03460402932c2211865498e1108572a4c31bf40b082fea4bf08a492ec32b06ed496e84d91e0a4b30d6c143817c96db0d6c1ac8b6ca4af05743fb52558a5606da929c15f0dea133a480c359120120ee2b9924f107622b2687c66309c12eb66878bb11759494610d81870a261b3281cc31f2071493e18f815d0dee0bfa687cbb11a1e192c66a524d835a06bc73e524b82d2138a8dfc739237d492610f817aa0cb1bd438e4b6382ba057c5b1503982ba490209acecd11e640e42109064826304d40988212a48f1cec8e65245a0c23b9420a904893e327c4293852b13d127c6528852913e1422e8459044a1930f8c86452438a4e14a42908ac6a4831ec48f6c21f23d948fe0068015019548f619287c6a4770644109523983220d3a609c06f1825484e0b09212a46f027491a45f18be20e4291ac62d052518660c8915c8c2f185c2c4861896af08643d9852516ad48ce85081049073058437e81fd10720bf28f4c22123d2041a8dac47909bd1fe62ac815f236a15ca0d8c18506ce08643fc81b101ee03f43ff87ed02e91fe63fc87f50fda1f0c07c8174a44b48940cb82eca46316c4374522f808e091a90bc681242d48b6037817aa44b1ef491282eea45718d414a4ffd84363ff2914c7390ec5489e1698696a44b1b0c28252238062020a910c433243f21dc45351078a46087c883521d82560bb290dc16909c1441e8d491070ec1486641d890683f30a1c0fc51bf8f5a46fa127c2c70496093c1965181a3020b1a90bc0ef058d48560f98106a4271bf417e5211850e3dd2907c8a12351483600b814a8fd71fac0d85205a40a21d2905c80110f51fee08387fb036948261928376a40f1ff40db48239082208a8dec66d047e238a480c1850e7624040db51258c8a0b643d691a7237a229c3c89124a40711e486c486381de218a900c0bb0fae21522f8c5f123fb42dc42651db80c608fc2ee8282a2b300ec8c550c9806a0e6a852c5d5078d3f2e09581509da3162c2ca86ec98f316e411c4c75846e08e4007910898e300cc635c5b50479314644688a4988705040d94c3381ae0412612c88b031b22842b940c181820632128c06302f502be12880af2245304e0ae817a8bd717ac038869522b20422439c89110e5256e33680d51142229c41087df11aa44ac4ad810497971f5c4664b579da2469a583ceaf1d4e1044755425184a202bc84c4a97882a3f02519c7070f4d271e1f6895f8cde10ca35fc6bf0f4d257633782b292b70a8c34b4811807a08f23c4c789083e10647db47899f7a10547e547518ea20d3a37dc4790a0a1e6c26f46418c86310a136c0d50cda45a2128c251015e44b2128c6fb0c822c1c6218a9718e214a44e380b5043202bc1ba83710406081418c8a33065a1e245e58677219608fc12883090f4e4324036895f214a04243d687dd18f220443a1826d2312476a3c4c06d059e04243ef88a70ad91bee3208b0718862a5c6388529138e02d463a82db0f664294519464198e219046218a970a52271c10c80af12be0dd41b88a330406081418c83251826057437d8789179619dc865823f049a09e48c7863b12b631e432b90e10f4e1bcc17f8839115215b24adc15d0a5202d410c87ad1ffa47ec45288a3186620dc43688df08920bfc2138c510de61e3c1f687a70ec631ac3a9835918491e261658b568df728cc0578371064a304c0ae831906ea080c0ff8c43152e14a44e380b50df6035c06a8c51179611248658c3304ee01bc0648e0a8df70da42ac8219015e04143ee87d90fbe20dc3e188a7030a3ff48d48c2518f21e248ae82e505f919066218a9718e2271c63a846108ca0f2c12e80af06ea) (ReplayFast.packedGroup 6 0x13ac0558d6f08ea378c35593391bf511d66e084cd1afe0de46b7859d046218846f193391bf6125c478884b0ca622ba055c4cd1afe13ac6f884750d4e1b540558dfb1b821a9c36a8de30d6636949ab8ded09220cbc873447589d637c46e084750ca7170c2e08cf488eb16746f6842100560de431082a3046222cc45784750fa6212c944853111e102ae31082310b3a194c1bc80ab1ba2379424b86ab237623c2329c621054608c42ce8dbd158a37141bf84230eb61aac23a40ab86f21274055911311e113ae05685bb0f4a1a941088561040a159c9a5935c88d7008c486415385624b9a05dc01902a5008600c814a800f0f2c22d40058256052a001c6d31ac602ec01584eb1be21e94352802b004235bc34380030ca636f2001c0210ca616740158007000600142b28dbb1b0e2b1430f841b0d160aa494788c5217622bc1ff86ab08da11ac6e584b919dd132e2dd9164817702ec2658df68d0f3724329c4b70d2513ae9a78dc089974c746b140bb9ac61b4c6f880bb0996123c25b84b91bbe36746e5841b0d160aa458344cb89d6081432984cb1b39194e20d861f012216742b0856305524a3c46587d50d0d13ae1028ddf0997132c1ba40bb8f4a18ec3528df10da6358c6b780bb09d6194c6e98d8b007a1a2c3498dbb092e2e6a349c5bb073d194e6f8859d0ac2158c30f841b0d261f5c4668653223e4a3c3ab931f1b051a4e20d80910ac2158c343c0bd03421532275c0bb1ac61b4c2b0856305520aac6c181d70a9902ee27580bb0552364a275c61f1bad02ee3698d63096e123c6f8859d1ade02ec6e98d8b1b760dfc3458421259a23c205dc6c90da6358c25b848f0f4a18ec3528df10b3a35bc28580ad0422158410285670122106c6e08881160e1fec4258855109e1a2c343806321761f5c8858d8f022e0ff41ff80bb017a447c23184eb01ae03ec1f481b507421a4c3fa47fb88360244364859d11022c1c4258855109e1a2c85d87d72216363c1fe83ff017602f488f84eb01ae08643fd454f83421d5c2a7520b87a622aa8dbc5c3008e099412244cb83ae15842b184b90995368e31682949adf12b49914d5b8d7612e496f48819b82375c6fd8de3092e4d32422c5610ac612d442288809aa719343458d529a9f1de437746d38da6358a483c90702f133462b285670b8617046a791831ab51b4e9ac8ded0da6375c6b793490f461ca420c85631bc6139c6684d6f9bda4d643698dd708324d246f885650ac635bc6fd87171bc6139c6d1920b198e15cc2b1920b063222943f691b71495482e10f8a4a9b4715842b18ccc9adf37ec38c8daa9a7f482c21949078fe6241a67cc46f07561ed2562c5650ace170c2e08d6f230636e2369cdc10f464d643948ded1be215842b385a100562b1499d884d216e37ec36987191b5634fc2e18da31a520994023935f265a33e29afcd291be216841e5935e9b4700c413d82369a7f43046b94d019a5234041338d929a0301241e685a10ac2159c67cc45d01e64b0a67ac5650ace35cc8c18dce958b12746fd46d38da637ea36ac5650ac634fa369c02b0b421e7c2b08563093a4cec42888cf0daa12f467a8cf90a22144c3698d01158a1a9c35686ab0f020d849928da28dab12742d085650ac604b424686a70da94d7e2b08567258617bc079868508c1462e01f918a9ba315942b385c30b8235d48c18dd0a6bb045c230535ba64e378a5f4cbe90d2d4d6699c8d62a6af1aec992c12b05e54c562dc8896a1eb1aec87a4897806608f2277c5630ace43ca06dc21f09de036a449c7750aa122068488561040a082c2b18881264921163bc854a89df1ecc3d6864c82fb45bc38f404b8d5a1f9c2d383790eb2047c36b86d5042e061c98a82e905ce147c277835902ba224c44b8837108a2004927804b02f94d5630f841709ce0fe29a9c4af264d4aee2c492baa6a330fc545851318794d3e2d991aaa69b10541ca534b87c64a429a4c4b1264502ae15180aaa68f15942b185670812101c00c93458b2a12329a1c0151d2113362b18567015218dc20744cb8ef2153a216c6bb05e5036e26684cb085e10b48bd40d981b2036c3da534191d21c7a99fd31d2516077299ec5b9226d4c862b2856326414cee20f83948fcb1f9436b495d81ba257299cc03d1d294cde99791a8a667115c999533582421aac8d65333842208142d9929121a6045a998c7b3234e4cbe5f48698a65b0f2c2b285671be234a41e983d11b82373c1e183c1001a16241ce4d3f825a123269bc5650ac60464090811f1a7e34dc362848ca64715942b19322a65704ac8a35329891e128c24c8d4d1a7e4c9e35c8484a64b076c2a65323825a121a990c38722054c7e0eb854e906717bc4198074a63b16d4408531b8ac6159c98cc62b080d4c5e02a83c2a59f1d4c0ce834e960f187c2d292ce8f131e2458353158d621cec17451c380be470a2b7c5590a461b442b7916f0e3947f68fe85eea553099c9545313809a0912988c5cd07894c3e9528470a61b1d1c280530b89ce32fa984c62d0cc14c1e316865ca60b18ac20553038526164412b53018c6e103205dc091083602ea97fc54b0326155297ec54b0aaa4bee0c98508a5f3436417843fd8122187c1fe52f78b820f4402483b2a5eb0c0412c52f38e921dfa917c5c3245d4bc622783c48f73202c3dc43fd88360ff2977c4210721)) (q (ReplayFast.packedGroup 6 0x260a19ad1911e1e16e481785bb203e36dc6da859b0cca08fc4c990971f1a0bd456e8fed066a259a811c3d3079a408c72849678d5a128c01688e10e2a48644b3471780aa0f12173c8e105d20b9c36b87170dee259c39d9218a3371ab408f82e8a12f16342c5879d1326425c1a7830102660bc2881c267220545967618e891b3a383a8b1cc7706b6426454a511f84ba407c3278d9d1ca144768fe83909b3b170c6ce510f855e1a0a860d1b7158a39440269023a04610f488e49938b161624860497585b20dd4114899306b625d2883c223022d440e8908e5082e3047c0b850fb91ca1c7253bd09914ed367601383d31b3a20ce023884b10aa213485487cf216e20ca860c2bb04ae005414950978f3a0d2c1a682bb16db0294149499b85760a424bbc375213229dc16d822912ee266c1ac89ac94ef29dc5b68bb285eb16342c4830125ea005c17a481b86fa206a3fcc21f0ff1093e075824e84db0b4c136495b85b2256a2f5c2db0bd515be3d4856ea12316749544e018a2246fa6ffc21b24a9379e3d69106982708746094d338b9234ca435c21b10d5211611088448b0b144c2c24de580564d32680c4951a0102f62d080bc9ba70dac95149c781ba271a62ec18b18b90eb61ad83ac9b2f0a8c6cb48078956201a6e8c265245d23c61bc88f091d70de4475489f8462227a275c13b09d5371625991629b5b004c8b84d9d8b42482a6cdc5bb226d365e04786210511362e279840c829b00f40a64d838e1e486a2d6c5c90b961e9a1f2c5ad07c935d62d690d29adb1bdc17e4d6b8b5e0a0a6b3c09d01320b126afd1a9243e10d26aec0190022044c0e780c49aab064c2824d538f421e7436391709a9b01741e14d47840e08040ee4481802e058c2404d358c5e103a699c6270b52166267cc281010d334e2e883c499a31e842b2816709c231fe02c8212984b088c0708212959309ec0434ac58b860912557c27f21f5258e35f82f29197159c0728212910b0e0c2ec90e090d7144c8d446798cf21662422c2d301aa48cc8d3483981ae19ac21a47d3814e13ec20647d1813a0a523dbc79d0ef91ace571806d134516160c381b68af7086c0da4557844249a20dbc21b036d13be3d890648977377c2668d80885f09c48e341718d5a0b9a06dc7b1043e309492940bd879a464a04accf506f6081410585630ace17745629353012a350c6f18003005204ec42281dd1bda06ac06d81711bae1334204931b1afe022c6fb82310546108c05e8ab1155633e43e8417189ce106455840db8ac215942b18aaf1592143c5654095958a00ec2db839f158a42446f684ef1bae4d4c6f184e7007616dc6b98cf5091e12ec6b1812124ee0f2c9a58d29004a02542bd859d08ee37dc44291a519a21f3c12e92af1b55025656284bb1ac616dc67a90911bda13bc6eb93531bc6139c9a58d29004a49dc1e5842f0242123c6b9837b0ca6158c04a86af0c4611dc402888512c61f3c20b8cd2812b2b1425d8d630b6e33d48488ded26a6378c2178d730ca602549458df6812b232c2778dd709ce0dec2b187d3082e258c40286b309de375c20b812109ce34441bd85610aca155c2b18567198e333465a817107564d2c4358d291496009406d8095001510be56293531bc612ec6b18121091e42446f684ef1bae16dc67a88831a02161493b83cb0f9a00ec1bd934b1a52364c024802504ce1f0403a808b0f6d05c66d284ef1bae139c68885570ac6105c9aa83ff085e02549a58d29149605c40b988391b560c0463f4d0182424b6a562c5dd158a1a4a3e9c61b0c3e1f4c6eb4ac59a022b146b94d2d85b6041a680ccf5074217741f48dc11736340467a4d0d916a483a677c11108b9334e01c8cd10b722b1411d928b04ba34cc9578dac99a316e4138823a999f1ec49284bff801e08f25d5c4991bc52e6e5838b9b1b82128c6fd4b9b9736123c9ad4b9b960e12646e04b078b76123c8b24ac584e649ea4b3c02d0726212c418811f05ce493c0a1496596a22d4c2898a70921b42a43e448cd8b2a163433048b3813a0a4a440c49108224c2a3fdc5b321a51f4e2b18567013e103a349cd6309d71a4c94584eb0d2607542b085630a9a13ac34987d30ff622023e9c1d500721f4c89b80cb0b12005488748818aca159c6e792c107811fee275869307421f4c3d285610ace1a9422d47d5879a37023e9c4b703aa0fa4088879fa5a6451a349c0031a851a1e110919a89d7000c3cf868709d61df42dc91371a8513ae3498687000613ac36987d30faa08141ba47d58f4a1e7c108820b03a644dc89c90c1058e0d942c5858d064a451c84b801923a11f4e6a38d4b0eb64ce46a646d585e20d42275c6930d0e1e943528df109d61b4e102837689d700f474a87a5042243044088237058e166c2c5858d0b76097413d86d509d637fc6cb8e011aea37146968de50d16011c1e9849717662ffc16592c289d708443d282c70ac2158c2b3840709d61b4c3e98bad0d16143c66747d39bba139c6f346d3975634341668bfc89d7158c6c58d9b1b1e105c27546938d0e000c6f8879f0aca158c2b38d3519a235ac6b3859d0d2635b43be875b21e635741be861f082e25944b38cd309ce357c8818d550d5a22cc8858d528d27000c99e8d348d0f000c05544eb89ce334a055d28b1a85000e001931b0156358a23ac4ab264d02ae6f88df70006) (q (ReplayFast.packedGroup 6 0x20d445a8179107204746b6861d066f1ac42e38337012543060eb814ea12f0274160506983b2131a7b0c237227200cc7b0503586be0bca7b0cad905a20b6c59787bb132d0cd619a84409d8b10e445f8f6088831104762502f815e281418f8b42a05b0ddc811c225019140763d281d3118d3dae1148e4f9c9e38961068116888311045aa4b6fa2ae01d2347c5430ef9110622085af0b721e8439580af0086177e38c908088830b9c2c585891c4a09ec1b68b6f0bbe1eec08b84410d05177e7128325065609ec13883190bbe1a3c3654ecb8e8246e2347c5b90b76162c15786811d96142c3478353169602bc50289971686157c06b836902ba3dac5ac836306be29c45a281850362243c0a08b530a862d327b5c6d1169a118429b8b49080e49126cec54508c1177e7128325065609ec13883190bbe1b2e59782d3132d177e2dc87b70d1e16ec2cd8665055e1a047658931125e2d645a580af140a265c5a1855f01ae177c38a86cb043a3dac1b4815d027605e43f4883510e21f0c93c88b51ada10cc091862301252dbe1738e25065640746ce4a79975e29e43fb8b6ea03b3894195823504e2162c2c48f8d0d06112c05785e7168d3e362c58f8790323db63e8809d06ba032a6cece25046a09ec138825d1ebe3bc42dc85bb0f6e36745ac8f6b815e1b442638b4c9ebf074c968814a9ebb036c5a74d9d8b7216ec2c5859b20ae3dbc73890871b3a104417a90689de307640644e258b5e162489c8237001a00cc1b68f5d04ae38947784f5d9eaa44e411b80330f762b6416d85e913553d562dc85af1e1f1e843944ef18b1616243418ad705a6260c07281169c4b099c7124ecba0ae3dbc7788e710faf098407e8db485cf0b9c76587d706e13c360be85729cdf05a4730c24906291f5e2dc87d69c9f162c2c49117022e232c071868297671bdc38f4977804e2eca3ebc79d0efe16342c585af0fae25dc15482a7053a3b247c5809d1cc21f425d9c0751327440445549778f3a1dfc4bb89930eba2d6256ed16f0ae5264e3eb827b0b5e39bc1ba9099045203248818eee92ef1f5c11a827b04e216bc72783752132080c1148b55132626b416980fd16823b244bb82c09327190c4cf80fd01923b224bbc58b1ebe1f423ebc5af0fae0aa415391391d911f5e2d7837504521f5c56c8977212e08dc01989930eba3c3c5d949939eda097c73747d78b5e40b45aa85af0b7640741ba82291e1e1f5c7c589931eaa08dc89c80331d92393c12f8adc8faf4644786864321ba21543eb802d046e44e40198ec91c9e03f49564f0f95d60b6c4d64ecb85ce3b162d7907c9cc31e741ba9099064a07fc11480c323be0d32596c7af0dee234e348871f11d2234a40cc0e30581203645388d50d210b9e17383708c9f0aec34142e78c9e0b9c19a82a7055209742c585bb04e209ec11a8819101a2cb47af8e1f9d8a104c761480d901a193a40cc29d054e0aa42c588191ed6387c2098ec50fa23e1a70fc58b1032166c8b287d11c52367479d48199f0a1f44761480d8d163102327c5b9101a0b9c3ce877f04ba0c642c5859b0b7609c413d82350c9e2cb47af8819054a458c7468ed51c2a0b641668db49033407c40c911e9b6f1054765464f84f609c42dd825d0632162c32782a50532458c16c82cd1b6e1f447468ed51b6a38526dbcf3f1f2636d4716464f8b7609742c5859b203e193c88f8e511c3e408c2e18f8d056236dc8604e57813a031a406c2e70b1616ec2dc827b046a20347878b2d1ebe3d7472b8e611c2a10545a44f5d846a16ec2dc827104f620345aa8f5d1e1e09747af858b0b12443c4cb902f0f761a0c21e844b206a0f445a3511783fe082408b510f81e60b4c5978681225a1182817c3d3168e162c2c489971b6a112c8874f5f8b1a162c3ce87a51ebe027414980cb018e0af40c88113205d440e07e89969e1f1e743bf8f0e9ed7162c2c484391d4a3d86341914308153d763ce877f0b1a162c3d28f5d16923c3c5968f61082a10447468f6b1ebe027414980cb057a06440e7902f869a48ec1818fed825e0bc27afc34f247206640654f0f96b22d141ac909914e1203611a827b0b76097418c859b203e193c88f8e510b1620347c68e1f165a409420a8ecb013a0a4c06382af01e636d270fc7d11d4a206676584152049203615890c11b6a203407980fd10323b2c44f80c7013e40926dbcdb521520b649644db5804e0f4c486c047236e243403a4b2d8f3a10e4976840a95bb03f44c14a778446076a4bac97515cd0b9e3ce85b90efe16ec173868b15ba0a9c56c8b87176629dc130875d212e3d7c21091391d1d2b76173868b0f3a16e43bf833505520a744ba826104ce2b7470f8e891e7600cc04e911695bb264c89c82a092eb2c843258b2c866b1a2c5aa42f58872437a173c79d0b721dfc19a82e705ea0b5c8b142f5a2c642644ba42e7a32216e42dd859b203e40bc7879023005a128c1c9884b109a42a485b910305ce3d5c2e190c1059a17ba173c5bb203e4644787802d0b3616e481784a307262144467884b106236dc6da8665047e425c17a8fed0d5a047c1734335866a2b6413385dd15ba44847124add8f3a16e43bf8ad9212e25da4b3c15f23d90cd68818ae70b76407c81185890b7240bc8c88f0f005a166c25183931096440c56f90a90b161a3c19a8f5721820abc16986830896) (ReplayFast.packedGroup 6 0x20342b952ad8a5a1d9a93bc573114a228441b8871086a49dc5ca52a987721a0a736c1330425397e81c8b429c2739b472f841b1c250ede2e383b6a547104c46b5299833a0654245528f82d20c5293bd24f16bd49a63e3846291f31ebc47c43a7802e020a1d2c3a7074a091292acf9f1c5a0f4c7c95251844215cc850d0a1020148ee2e39312a0cf419c776841520a548e683e8ee30842411a919c6e30e51481e0c39207245143a67349049079e416a0f3c9b10a0d06e60dc81e7037526a64d4899aa1bb06148bb502383da06d256bc99b13522b5c4cdc99b16092cf641b8d6c95cf14ac7fe90e903752b5e16b90dc93532d5416a89c493372b6416c898693132b7c16c89888c47261456b8ae713520b3c59e42e7878a03ac16040ff81fe188c173899b06ee08048d187a10b7216bc139872b062a010c80bcf8305b23d42749c1950de1266e89082e78c4603fc173902306ee468c10090170b5e35ac3d085b90e56266c74992331ea209248d2523385b20b347c18249135d3e0e057896b063e26ca4cdc58b0b121e8415d8f831335405e8d189850d021f1c2304f83867e4d0c1494e939d263afc14d8f829d833b0415490169d270aa414e8e92a047188c1bb91a320453d460578c11063e28c2724c0af13862704667897a9c3b3d4472482611c393d46133825f1ea140567758e2a9c97405472583d3200520b6562882d05c148be3258e008c47483c31152198a6e47da856c09b2159434604f80c695eb43ac18b418f831e06641b24991859a0b5c86885e715e926164c882d9059a0b5c4c2520f84f64482905cbbb059a30c28dfccc30c8a331264bc6450c8e325a58cd0d116320b245f150d1859a0b5c57750c5833a0d42657ccaf0c96325284bc05f04ad4076322864716450afe3ce87a50f42431415f4f558dee43446094e4f808e25da50ac0e7212d20262e191b70d6320242f7462385ce162c2c485bb0b5e285431183e9087a1a0c1b687bb007244e413886b08c4728547aa82e701fe188c2238e4f13891a3e3ce868e9c9f16bc2dd83e907420c64727832523ee19946278a31182231042af80d7086a08741b4815d016e21d443d87ed1002407462d88150a6e2a540c38c68a03b05e40a08a9506c6076463b864b1dc9393e16a8b048c4728542d785bb07d210f42304337863219944ab80af12aa31bc62783250ab208843d880d71462304491085731c9e0da40ae86f7114a228441b87c3116a493c6b681230c460cda7b6c6f70add393e0578c6f189e1ec41108435243e15ca50acf5505ce03fc2c58589142a0db480e844f1c9e1a0c01c9139021a09c47b682c0a03b46fc22f4f6b850e3a6a579ce671cb6394a220c20908820b024d8c19d03260d924c8caf313220b244d84af385960b54579434186820bca4e7cb1905aa273a50acf5505ce16e42dd80ff0b1a162c2c4879d0f4a3dac11a920b06da0c941958e4f021a285480e91fd0d0622cc21c8a7904260d44637815714f20d4c3ce920f06ca1df428580af152a308c3d887f6a41f0d4c1b181d90a0e131c63b80af1462316c63486d10e72379a905c463237f1a048d2c9c505962f227b5d1391ed646944c882c9237e26c28d2c2cb05aa46fc5794f5585ce16bc2dd80ff234a09c411a8f5506da1ac416b82cd05b2482a76fc3ed1dbd482e4dc86471cd241f48248db51ecd1ac62c585891c9e112c35851d1936625ac4e180af2373057437b90390f66087c2b988a50fda20dc4748179249e1c7c486c02512193d5617380ff234a08d413883190b1616247aa836d064a474472791b9089e1ac28dcc2cd23fa2eec0578bb7143646e45e351fd8d02116a8efcc2f1512333c61651d1859a0b645da89aea37f1a0423151b98dee087c3d985e71e19469616b82d922720db47278986a2f71e8439751659b060cb28b1c6f702ba45ea8a1d0c50425447e3d8910f843e15ca880c00d2531437616d8996a15b070c0614ad795ae0b4416d89949f2b23dc0a74f5f806e3d7a501ca0305a227ca7c6c15d23d93e1e56c8f6185a22cba730d27911c9217e85682448b7f203c42f85be9c47091441682dc976b1a0422f4b7d96fa190c5b84ad793060b4c56b4a798136070c065468d95be0b6c4ce464181fa267a220c345014a478207fc0ff16a90cd63d88f0c81ff0cd42d785b90f4203fc3958377234608047b087a10d96403c730902e81ff110419a85af0b760b9c2c58f6104f60db4195832501fe393c3208e55015e1a345024a158f4a0bc41778341025e084a346cb4320722d4c2278b4921be104c72f464186da3d8413d8325065608d413883190d1a16e43208a17140e1bdc50b8e4f0b1616247c6871f0d0623b4454844f142a282c2b586430a161edc50c464186da3d8413d8325065608d4138868d0b5e16ec3208b431c9e162c47c8a790d022cbc45982b1089610f47c88f95079e2d1a53cc58b0b121ac67c386828c830db472785b90b1616245b2815d0c823e34341464186a61e742278641176a1df41b1835f0a1629e207fcf61064a0cac13d8271063216bc2dd80af01fe388c502822f1caa0de42cd868d0cca265c5a186cb043a1a045a580d70d6103fe50283191ec20cac19280af0b361a343328931125e265c5a186cb01f203fc34086b116951fc65ac864316911ac62af815d0dee0da438f88f911da23943f8887903fa))))) (q (q (q (ReplayFast.packedGroup 6 0x251407c91a306321be4192925f01fe115c17d86750cee19942ac87ad144e192c29380af144a286c5148a2101ba1bdc2b588a51142228c474887124f221b45d9843514460f3484d8429017227924a2c59b01fe19dc33a80f905f6115c89186f924be468c1928ae923460c645dd8c2f06a6199410f8c270c9647343c787350e6e149c10f87ad0ae62294451883711be1d8c0578c291806251c4a280dd02ba4b6c17e8d5f24da171c9b34b3387461bf490246f981fe19dc17d80f908ae448c8d186f915d308a449bc0ff08ae1a8433a8589103616ec9078af28df32bec1648bba85f703fc07c845905f517b610b8d3e85f717b407c82fb24be02ba17dca0501f203fc33a91a3046e19dc709800d19a619942cd85ed05f624dc37c832c926f0c641938ad900e62d4c199815d1685206e38b85c587820f1400680590b8a334237cc319064e360c5748baf174601cc0af83328b8b29e408b43338f5a47b217dc31914122ddc599893716e62dec5b88adf0ab21eb410f852706d6037419391a91abe2d6c45288a102ba090441b882110e21f0c17f82fb056e10cc19985c50df2206a73bc7371c93090c04945ed81fe03e422c80ff0bda03e48d18319064a384c33a86770cca2d1c3d48b5316922cbc5028b4b1686087c29380dd20721bdc6af83d11e19384e07c845701fd379e3688b4c8bdb03e48d180ff1bce19d42c586a108ae2d24502920f227208dc007840b15b22d1c03985ed1c25379e34f80fe98271ea436892ac96831b943474ae7843e15bc368878f1bcd29fe0a081b8920315048e2410180de4b7a07ccb4101fe4c940578a7f02020dac07c8b4101fe19d43ce8665120248f48968353137226ec4d9855f0dee2b9c84d9127136a272439d87a90c9622d43cc88f510ee1d8c4af89c70a160fac0f389c095cf03e407f8901020226e48968a7f0cee162c064897b01722b9c4e4835f05223dac4da4ae78172192c34f8ee4920329fc07c89012132426c8938353136a27244dc896b23ea270a480ca7f020203e45a080ff12d625ec4e193250cea1e744dc8901043e429c05c85291392228c32b90e5229a26d41af85b90efd240632587a91376270c4bd821f0a4e3ff405c835b120222847248ae7136a21c40ce814112be26f41f5850908ce11e406d89be97a3433c38e4bcf867e0a4253fc0f9132d06ee37b9278820303e407f8677135d03e60dd82cb01fe19dc50d80f9043a06ec1658b4101fe19d433b8a7f00de2efc5e38bbd01ae48f43e380b702022edc18c91f3182529fe07c81bb059603fc33b8bbb08a62f1a41dc0b7016629fa07cc0ff0cea15a407c83cb08b903e65a080ff01f24c9405740f9843a06ec1658b4101fe19d433b90a7114e1f7c41d80f914f62efc05991d89077429c45087b10ab219dc33290992136449c112835306ee0c9441d86f7177249e45e6483b979e2f4c9238bd081f303f407c821d214e228c87288a110e2229444487b10ad206ec16580ff1682180c12e86750cee16343ce8665019229ec5df8bbd244210d429483eb07da45345e28bb9033a141c284846701b62f0c9a4847910762f040a78555176e05042528e810e3239da853c7b10ae5343605a8a72837706ec50247efa4f243ea0ddc1bb26ee03545a080ff0cea199410e806f214e2d2c5a9855f247a1f1c5a18319065602bc37b8c130fd21fbc3ef81011a1a29c484d9127168a2d643d49278a4a31fa460950a7837601bc9bb80d5168203fc853822506ee49741928e5f9cbe02ba853c06f0c0629c48f580af0f624944686c0b5169106ee502937701fe2d04332821d0376426c893822506ee49741928d0d214e2d1a686c36b0ab22d245a28b59015e2d0c39d87ad0a4e1bdc68641bb96824ddc0648b47037629c2992c60323d71e849bc41bb81fe06ec853c45316a539de3d0832506e20ddc73b835f04024c9418941bb81aa03fc301825d0cea1a143d08b4b126224bc5a481bb26f202ba0ddc529016a087433287b10ada357c91088a3114e0fbc87287df020201ac03290a723d606ea853c59b028204f4005885511860e4c96390a6a3d747ac1a9937b06320dc28f5c1ed23d606ca9bdd19f0ad94de6195872ea6ef03fc33b8b2ea6eb05a418b53738dbe1ca25a0c0ff0cee2d049b8d37105aa0b244d75371930e0b2c5764b4181fe19dc501c99715b20b3c59749ad935a0b3c5a049f594060b5c16689f48bcb14a42f2536f82c2133a2f2c5e522994db654a814118b54dae9a6912ca6d329c40a08b4ca6cf047c049490d921a49b29b2c6cb234a2d52365c6cb26c70b3416c89aea6c30c9c395498f843e08744c7535f8a521b329aecb5325b62d0a7c3cf8726b70b5c1668aec866f0cdc4e2535985922f22596c5e71659262690f88388d1b1a3416b8988a6ab0b5c581534da3f2197a9a4c5bf24754d0e893865e81ff16d407f533b85b226da996c1ff0a0948169028434a64f11a426752df82be4b7c2c0817aa647058c245531f9e2a3c7c1e68f2ca6270e846c152df82be4b7a985c1ed12154bd60ae8d6ca5db0b946b6514d84360d548a652e78f624b6a96fc3a30dea134296dc21f10754b463d98572a59b1ecc2b547eb842e1fac0bc48d38f5e234a2c3c5870dad4b2629c850695e73bac57948f98bce23e2406c5e710194b062208212a55f496c0654c2d984e4554616480d8f66) (ReplayFast.packedGroup 6 0x284e2e4860e9423189c32e467d864a468a33cc67d0cf128361758312940f001c36549ab8ffe2292080c21d020110d69a48434934b1ea4368871c800f001c69f49998a4a05042b682dda33a05da003cb73000e211c16e491ba04a36dc80f48f99e5e1a2c7964847845a4972347c47d1aa913b61c5904685bb0b7405743d58a6e36a216ec00709da2dcc22a89e30f8e0c6416e867701f219ec32e8665126610c41d2d2750d1d0b7650284ed01e60abc5b9825d05ba20a485480070f8e0c644f186770cfe03e422a860f0cca0e941cc83d5224e10c65a18b470fe22cb21eac14f26d22d245a385e707163c621d2c7af0d020abc3328b7516c22e342f388f917660e9459688ed108e21e41ea843108262e02276c67709da0f2c5da44ed968e13b4502482fa02240042108eba89db20bc0038b730d0203e44f180af123644b41a9822d09da205447b91f70a6e2d2c5388b4916b224d68aa8b5089db44b41a987c706322d8c5a18b4d132e2d2c37b83690f5e087406b8b4f09da1ffe4748baf0d924192276cb490abe1ebc3ce866510ea23ec45b87ff086605fc27683eb16a2141c29c8b590fe2304a48dc67b0cfe24364998598905f001c5b986770cf619fc34080f90cca1e844f187c7225a47dc18c934d015e1ebc4178b430dee2434588847b0a6e0e841ed891b0d921c744768879169620e4218899f07da269248dc0f91022130a486d1f7225a2ccc5a5912d02ba0d4c3e383190abe265c5a48b4d162e2d64893835f26d229c40d88b44905f0e1c2cc47cd88fa1b1a37ec6c90d8d13a623d84df09b6059c1e24387870e0e0c26d43ab82ba40e496d890d176501161c386c50b31001e33b80450d02001a0b0c2ed0d8d01160228b730656246c5a3404596a613a43408b7313c6097415786650ab21ecc0228ba3142e2e545b2815f043e0da437e8573114a22844468837116a133c268846707560ea40b089ab1c46468c18c926082c315643ce866501ae48843e183eb09da05fc2848ba8808b1ecc274868116e6278c12e82af0cca058407991a305ba0c6441787cd140a087c5b191ed24da009403a80450092011c93b41618f6613a43408b7313c60abc0b08999126905862ac879d0cca2834503896914220da40b086f70442035c2b99221114a22841f5888d116a1f0c26784ed02fe119c2848a1293331ecc5b989e3043e15cc45288e916be26645a14b5f843e1ecc2b988a511d22dcc4f1825d0cf619fc15780f906322d0c37b92db0e3a4d2449986c9175e16624f1c3252412262612490cc89d31a045b9867f01f21e84274925d0656080448d84e1257a0f1248dc7a11227183439744e9815e1c4c5a98b47123603e45b989130f4239bc34082af09d224e6040887ba26e1eea274c5590f5e19943d0893908f6137c0ab8207126a2834503896906d21bdc11080d71072357c43d88770a1620043cc8da909d2284a49cc7af126a283450789691312278a49ac7af043e15cc45288a111d221c449a893913330c7c49ed2db127740e48ed8bb29273097418c8b4b1072474249ac99910722d7a48dc4c9055e2dcc12e93490f422dcc7378a050f5e4d72489c7a11cde132412e867b0cfe1a041578665127624e43d9893d123624d410f823f2692429c4508871107210d448980cf0b32004c5a390cf903202043dd809d255d246e48d8598927b24f42cc49399272166249dc93b0b3124d6894891b25b624d2737c3251cdd2ebe37e81610f3a1e844468837175d43260bd82670e3d3dae37a815f043e15cc8f688a504ce4d0278fc21f0282467c8394eeb82be036c832849b24d9386e1cc8eea9c274da45024d3f8cee2d525d7c4cf2426119c17286c696e703e411c4a198d721bb24f1d2d1259a41cc10f852313c6449c50c4b6ba24e053a599c7790dd52c5e36886432101244e4898598962311ec26d49ad88f6436249bc7ad126d23d693c88f48fdf1bdc3f749378a4e15aa167c9a3059e2b8a17dc9ad15d503fe51689e504362c4207cc0ff01f2448c11491a308ae0bec49b8a24962b26c42844b118ada228c05c90e50b092ba62118ece94e7138499184da8bdb028414942fb81f203fc22c80ff0f421a84539923316222ba407f867501f2448c22b8a7305f6449c1af869f0f3a1b943be853d16d60b248d182290cca2c542f68325126e2c5a2f6c36b189a303c6108c671526157c06e815d030a0fb42f64b15962203fc07c912308ae08a48d1893719252c4610f8ae901fe19d407c912308ae29cc17d912706be1a7c3ce86e50efa14f45b582c90a16468c1a982290ada22844388937241e2ccc1928b0f1622271c58a4b6b8a162dcc5c98b8516d62e9c439cc5d10e6271a5b9c50b043e15b4450887116922d2c4e38b5096cf142410384e294e703fc35087a105f64dcc07c91230452468c49b8ae901fe03e489183530d42115c17d912706be162433a8229103629cc16480ff22460d7c89384570d3e468c1a982290f3a16e4907877d0a162bec1928c2f166702bc3d88c03182e495c5444a73829e4da45398f2d1e3e0f341e88f152192386a539cb7b16ea2ddc53990dd16cd0bee07c80ff08ae0bec8d18229224624dc61a4ae981fe19dc07c912308ae468c11489371775251e0a08a7a928b087c0ae937a85f703e407f845905f51ff606e86f982c22cca0dac7610ffa06d217dc945145e)) (q (ReplayFast.packedGroup 6 0x277607c86771426001c16b8b6515f62c244d5c5e70c8a41f223fc8f5234603e423f88f5057e115433e899ba6aa001a47ac677000e23d44f1901705b20afc34086651336449c84d89c3102a1ebc16c89b3137627244de89b50dee157c73089a493370afc4cd867711ea278c003901713560b644bd815d225a0d4c116800705b2277447b835f137a26d40a081850fd602e44dc49dd800e0b6407c8b651392191406489b901723b924d5c00705b226ca4cdc00705b2270a416c53d08fa48943634069843e429c45288e90f6240e496d8bb300d220b24b9c15d25d90afe15f85690cee47f2044c03901110eae10f90a7114a23a43d883aa92734254150490d85764332347c47d16290bee78f81ed05f50cde29f868e857f03e415f8337234611fe49c832c866f0afc07c867d04710bee0a09176857f02bc4ee8337057e19dc34080070f3a19943d889ab05f625cc51d8a550dee0ddc1b881ff044a0d4c4f680b324c6488466788a507d62974446850908ce11fc9b78a5885f726ac4ee8337057e19dc00389c5079619dc80b890d05f63042486c6770d02266c4864a03863e0bea4eec9ab000e19dc80b89ab000e0b5c4ee4337815e280c33b89c511ea280c4d582210f620c642b486770d02429c45288e918221bdc5d9871d0b3e0cda501c007135623d412e831913bb0f2c16c8569055e47424d5c9e311e9266e3d88677055e199416a9263133626ac585499b8f620b5493180d71616228496d843590e210d2486cb2505aa277215fc99b234624344cd80f922520e0400983830102038c11487bb219e0dd453c82bf07d105f685386f502f9266e07c9129000e19dc4ac82d91231243607c917d225123d633b80070dfb266c16b89a8800f001c37e8b730c1247aa448c7a1253d06e61d185730363487c3c54007940a02bc0dc81b1102a06e437e84590362449c5ac81b903621bf48938ba3225a0d4c84d8675000e199458b923d169a2d2429687a9165e2d2c5a28b4306d6157c39d86f723821d8241ac5930b2a1a0a3a0c71d0b3e060217ec55f18ba1d0444841b183620bf45aa81b908a619cc33a86710f8e0c6407c87a108b224345a58997168e13a40808b4e83031bdc0ae836b0f52085c41a87c3116a493c6b681811ced06c653881b90dfa11640dc87c714060c9489688f526d21bf41af867506a60c645a58b43168a265c2af815d0361280e0dc80070dfa1164501493d82ba1bdc5e845818b02494a49dc2eb22e124ce175834b16da0d3247acba30dd6053c9b48f308373281405781b916a51fbe0b4847b062e425c92541b983721fbc17e91a316aa19cc33a8671063203cc00380f9065a097417188292172087c85388a110e2229447487b10cca2cbc4868b4b16861ffc3c59039076a2eca464c79d0f420bac47a83168fdf06e48d1867d0f62087c18c80070cca1e8485388a110e21bf433a8b4b15b22cbc7b5878b169e0e8490d46fd85fa2d5217dc21f214e45bc3f742cf88ce1bf20dcc0af16a628144cb81b906e20ddc10081ff042a0bf407c82fb205e0b3c5aa42fb962e0bf41b88377042a2d5410081ff01f20b3c17d916f214d0b3e33986750ce20d4c3d0831305ca011416787b10f3a19945a58b452442429c1f588a10a1220fc4648b508fdf1ec449e42fb8f622d0c49d935c859f0bac48641b983720bf400380f9140a2c5c10f83190f6219943d0832516862d5459789330cea45c45a590a7114a22843ff8871169e1e2c1d08b10837302bc0dc822506ee42641a9909b224e001c3328b53140a1ec418c87ef064a0b3c57382fa837302bc0dc8b52836b14c40da4b37829e3c220dccb37140a29c43d8837106a60ddc10a8b4d0a4a05048399177114a228c0f687ed21ca05dc88181b8966f0c6458b832516a602bc5028b4d14e22d0c3d8815d1e3d2c5e0038a02859f0b3c59b44ed8bce13b217ec2fd1409285e0a0838b1e29281e0bf890e920f053c78542fd85fa281c003925f1f0d23d610383508fef1b743be4431887a138217ec0af140e001c21885930d0a1654341844f140e001c17e8f870cfa2e5217eca07000e10c42c986850b2a1a0c2278a0704520dd417e835f06a62c5c5a18b5302ba1ebc538903900c61fdc5a242fd940e001c21885930d0a1654341844f0cca001c50391a304520dd450b831905fa2d4a2b7c21f0add10c60578b63140e08a41ba8b1701f210c4893909b0dd2205407c868516ca1ebc1a9866516862d645a28b490fe22d3437b8de70a5a1d8c70288f488632d8c5038229086223dc07c8685140e2d8c2188a1104520dd41af87af23460c6458b86650dda4da43db8539168629c45a28b5106d2057437b82170ab61d04483443196c6281c8d18319162e199422a84309747379c5ac4b63962e2d8c0578b9596a61ebc84d91270cca156410f857311422d0c5ac81bb16892d8e0578b1716c62d4a5b2c6270cb52d8e3d78a0704520dd41a991a30632001c3328a7105fa0d7c5a18b4502ba40e403187f78fee17862948b4885fb29c41a98365065e2d6410f85590f5e14ac5a18b2f125e24c48d48b3306d2057437b88a5114204f441b88e9116a0bfc17e871f0e6a1cdc12185e101251fbe5ac85591bce2b9c5b087ef16d12d7e31888b29667085c8d488a511461fb4872902302f122464488902962f281c0038a178cfa3e1a2e4c5c90c21) (ReplayFast.packedGroup 6 0x46a445288a111461fb441b887121ca237c00e825102fe063c0ca8dff0de202b488b4251843e1e74128835105ca0b8497a8c0684a31e94149809d01be084c08b815704a10b8617287bd25ea303428483eb12bd007629587b1199e0aa4914401b8f3a19d4338917106d6006c00e89611282252414982f10a56057406e8a0706a10b3e33983190f62087c3ce87a1064a24a45848aff0a5645c48d482eb114a1fbc44688e9160213bc1679252827b0684114837506ca0cbc1a991a306321ec410f855906d619944ab895518ee2c14295867d23522ccc60888a5114204f437b815d106e23a445a871d249e35b439a87370d9e3922034c1a1000e0b2c1d282bf01f2469417083191f060dc49b8891906ca01a48b842e18cea1ec410f8559000e0b2c07c866513924dc448c89bb122a245c295917101ba46a435388a5114223a441f9259136a01a44d986f70e822eca034c7a1064a0bac1bb82010625011615f8bc705c2449c15f8a7b05c20e9415f804500d20ba618f8bb680d30ba415f83a505c2011421a80f323460cb412e8bb700d20eaa21ac6730cea19c43d880f90cca120412e89af127e2efc5db92630b32035c0ae92db114a22848fd87ff08690ba615f83a5179101163d8821f000e0114891835306be2ee40c291f1177901163d8800701f21e7433287a1179219c433a867305d20c641bb8371135e2efc0ff820106a602cc9108313199e0fac022850917890ba633a87b1000e03e41d18481064a0dc41af89af127e2efc5e08bb922e2035c1b38185135a1fe45e142e1857e2f1c15f83a509da0b845e4822906ea0d4c8d18319000e03e41748bcd043e19cc338822906ea0d4c3ce893f14f6166419b8bbd245e2f12174cbcd15ce2f02170c4ed04520dd48d183a5057e2f242e481a106a60c6407983a5057e03e41b2832d04ba0b844148831178e0cbc10b87b1179a24fc5db852b22e205748d48b330d4e229409e82e916791726114837523460c6433e8bc7179a085c00383a317821ec433981a101f21e842958aed127e46a42e49171114a1fb447487ef17861bd40af90c889db0e9415f84ed06320c7c1b88377044a080400380f9234a2edc3d083130b9324fc49d836489db0e9415f84ed0b922f1c5e689af0f6215643328a7b21362edc37b8bb924c649e445045c989da001c07c91a5178e4dc412e89af179a1ec433a82170cca14ac5db893f177e46a40ae917101ae22948fd87ff25b64d246af44ed8d9613b400385c9044a0ddc3f5c32526e1172600380f90f4224842e49171064a0ddc1b88201141a0d92365c6810342001c07c87a126e20c941bb837104020d9418982eb0d1f36b411e4681a34a001a2e4c97905aa29a2276ca830c4608949044481a6e2001a1d1c7b107450f5614e8e9c874b02bc15f86cb000e0e941ea867d23460c641668665177a191c24043a5874a0afc36583d5224e001c1668a7b0cfa468c18c800705b20b3416b8665042e2edc5e38bbd0c8e20348dc43d5857e3e1a1d2c0af074a0afc36591a3063203e43428b65000e0b3433283d50cfa13b45e98bf10c8e11545968be689db0afc36591a301f2001c3428b65074a0f5433e8319059a1994322848188aa2edc5968bba88ff18c414843d585ae1a142e4901d08aa264483e43a5857e001c1668bc70d96468c18c800705b20b3416b8665043e3e1c33e8bcd0c8a20348dc8bb68747087c29282fb028241cc78f82a5114607b487281b285eb005407591e0857f0e9417a83a3057e205451743a58cee0e8c1d28a3085eb0e8c33b8a3107460afc17a83a513da28ba1d2c0af01f219dc1d282bf074628bc22a8a130732289451584ed144d0bd600382d7074a08a41ba835307460afc34080f908fe0bd4240891f14ae27bc5328a4f225245541ea8a5e89030e9423f80f9000e0afc1d182d705ea11548d183190cca12044f1868f0c8a28945968a208d1f19945238a3d14a2179c37b88d287ab26c41ea44818cee284c5b28a01135627e217ac22906ea468c18c866514c224744f589ff14c644a44f1864514720bd45968a4285eb298c3408a5306a619ec3ce80810f760bd452691550d1e296a23fc0af000e0afc1d183a501f2468c33b8b65145e1bac16b83190cca27dc4f18455142628944ee8a34874b0e8c33b8a310746001c16c896a874702bc15f86770d02199423f83a3044a449c84d8377063223d46278c771846157c3d48b7313c6304437b927911ca269440a8c5a874711fc33b867f0d02001c07c87a109021fac6188959189e44a44d484e9142231041e08c63074a0e8c63b864b20b526a633b8a95186203e40a78c5b0732285c6204481890211543f5c47f057e23d2240c47f057e19dc003848118de44b411687c711ee0d4c1af83191352308c4e28c11152a4db40c280b302ba1faa240c47f057e19dc47a89a914aa47dc0648537152a1a0433d84070cee11fc07c8b65000e27146278c77188231a4059848094ab1f1c18c8c11152a31dc62d899b8f52266a4d4c9e3135123d633b8c6e8903192c76f447f91ea468c07c847f09020cb243dc141151512068d1827b10f50586240847b02c1234e32388d2947719143238c4493bb179c32290890da22cb4604499b842e0504368893c88ff23d407c867708fe284c00382d7057e19f44ee899b13da0e6457d8afd09da2bfa4f6c54323ed))) (q (q (ReplayFast.packedGroup 6 0xd7c23f80f900d228441d2936d029e062c003401b80d2001c08082c9074a2c1402291a3003a05e400d804501f2151411e9137036105e60bc801b803602ba0bcc2bf003a426c23f80450cfa08a41ba91a301f201a45b28101074a001c33287a108aa0e64509844f034a16442ca826b031a206c0ec853b241e29cc0bc41b19022483c88b909e834b03e40038b65089e11541cc86650f421a0c2e89137241e045c10684e1031a05e60d28c311cb648e200ec0af008a08a41ba8365234619f407c8069057e1e7400e81790b2a18c40d841798cfa468c07c879d089e1a0c2c98179036308f489b920f0022445c36a41a5992a32e466587fd1905065625f84c70d721ba20c6cf8f053a41220c5cf2f053a3be20c0c459008905e65ff829282c308ac47b4101874a0afc5e48069815e011422c801c808b01140038069059625aa034c2bf143601160348045015d01a603480ae812714949bd4069a24e0e9415f800701f200748d289ed029e114c1cc8069059629ec5e08bbb142e2ef2034c97b137226f450b89b6808b00743e38319074a0afc00380f90cca011416587eb234a19d422989c9137624644d987a90abe03748b886f700d226f44cd89a512f6239484d9279136901a64db8675137619cc33287a109d21be44df4045803a1f1c18c83a5057e001c33287eb179219d4022909b177226bc5e68bb7177e114c3d486f70abe2eec93c9250808b0afc1d2801d0f8e2f2400387eb063203e433986750f4226bc5e6893f176e2efc53d917113362f0422984e9177604045e1401d800e1994022836b0592006c3ab9127027a19d40c091a322460c641a9835f003a2a4c6268951129e2c0c61082170abe037433e8287030a303c0ae8dd30f86210c3f4833d02f21e1c0a08068803b006c0c0912306be468c18c813d0cea449c0038045059203e4332821f0f62062c33e8457003a2a145468195151100763328675034a0a1c3d8821f0ab21d5c1b5879d0f420e8c0c2818d02c21bdc04981b11292312c8b8853d244a00720d8c15d043e15641b580dd0f86228485341618cea1e7433287a11806301c4a081b922e2302c36e8160831b30244a5894d031a311a0d2c7b1043e306c6008195182d062e3d8821f15f229ac57e80b90bc9060600380450596270c09e86750036449c3ab8007008a0b2c15f86650ab2087c3d8818103160d7c4bd8f83074606920c5d127000e0b2c4bd8371063206043d8821f0ab219d43ab8007059619941d1818b034b245448b89bb136a26cc1438185031b0574034418b86ea07fc33a867106d61e741a7915d137626cc14980a90f7a03740ae8509031e27020c0c675224e001c16582c901f219943d081810fd60ddc1b8820106a60c4c18a89bb12f626d4172823f01ba0a1c0c282b710460ce20c0c6710f3a0d7c1b88933064a24448b8413d8036001c02283a5057e03e43408c6f22460d7c8d18319224e1d5c164836b0f3a19943d08559043e1ec454a8957160a25644aa8c23074619f4143818518b6304437b815d00d2313c33c86dd012620b463440938ab23b2c43540698dee0dac06e8dd3104e23b445c82b717661c7439e873f0486167c2c3401d8dba1f3200dc01d008a006c034912306a6468c18c867506d6001c07c879d0cca024c09e909b189a31cc4a98c21181e157c3d49171050e1cec37b8903116e2104474833d134a062c62c833718cd04f622b836518e60cbc1a983190cea19943d48c2f152631344a8894f12a6303c10b855f01ba45c437b815d0d4e04f449e871d11da23944738dd30302237c0d286490ecd04f64cd8c5912a645c4353815d0cea313406e855f042e253c4a887a90cca1b2436781810fd223940bd8bb307a21be43c58c6110ea11ec41b89731aa5024e00382c90cfa2c0a034c0070596270a00ec01b074a31ba00dc01b0f62087c02283a5057e199400e86710cea19cc03491a322460c641a9809306ca04f422b818d182a30d462981958dee057478691ed0ae60f440d8418d8ce619c410f836b000e03e43ce866515ce065412887b10ab225040c6894284a31ec42ac8599066e07f48d488a11146237c1288c1f03763032128c7b10ab21ce491488b50c961bdc60241fd8a4e144461e41958f6215646048c1d031b1bdc93c818c827b0afc1d280450036007433886750ce601a40498007059219f4584867d22460d4c10f8af90e76048e8e68afc81270afc1d2801d0ce219d4339806922460d4c8d18319000e0b2407c879d0cca426c09e8a99065e1ec410f855906d62b9c5478a8d150a2494491892701ba1bdc0ae85990d4e06548d488a5114220dc47488b50f86493c97a8bb30e3a1cdc09182430b3e024a0cac50b0a222a440ce847d0a0904f684d867d14d501a600382cb01f21e743328069027a0c649b8832513921ec410f855905960dac4bd89b5136626ec48c873b0dee05747b680dd0b3222e44de81fd066e062c4e0413d86ee0dc4112836480d30b2c84d897a803b001c164836b0d022a5484d8b050cfa31dc3d8821f0ab219946118c110e761bdc45a88a12352149c620401b83421ec4003804505920dac1d282bf01f21e74034822923460dd418c8365074604f43388675059e0cb400d8597003a317c6298c1501ba05740c78c6d033a11f42848bff0815063e2898187121d00763d881a106ca001c1a9821f0a56) (ReplayFast.packedGroup 6 0x15741d743fb81220fea1c7c02d09320e3c1eb84738ab615740908472913342ec44c4b9580920ec21ffc61f07fd2db602090b489a34b4462884d080a746542c4805296cf1b6436f867896c71c143d342ff8de61e8417f823f058d2d060549300967b114407190cb15f3017c57c4b3380224b82592cecf1db20f347714b17962a265c05c897a962b02d405b8a70962302dc6864b0ba3f244b24c3c98700de27da580ca2500da26da57cc5d907892bd6039807112d52b9e1a3922a94c319dc8658a6105852b3e2c8858b0c292ad635f82ee953330d45398c2a94db29b403689e6950b450c8654a8385860b14075825894e71b440574a698d821af43d34a5f8c521982217ca5f231e1f1c217912c94cb16cc1ce4a63a60a22fc07382c4885f19dc21785b521960b0c316930906be2986073829494bf1f1c52ec27d02a9296610b821912dd28fe4e58b0f00da28fa52bc6b70d6a1e9a52ac5b90ddd1aa63a4835081bb037435444698aca158c2b38c49189611a46234a519b56084a527c7950e3d291e2d4860e8e031c0437f8598947b19ac34b499b8e1e266a51cc7030e51288e303872e942f08749164a138dc21ca2506c7b324c510162028444940f088c53b877b03b9280636c872893ff135402e83c693f31c0c27047e58b4e1d6435687e493e338e47ed83d31f7527be2ea87a693bb16b430749cf8922127483a46998f5e1a624dfc5930c1d245648a8fba936b164c02c49af924e3ef47f284a31dfd26b62c492b8810b015404249ab9f7a3f5424c8efe86b708641ad80b3240d00fe01f839a935318cc20345498a921e124d2c79d0d4918062fc860121c121ae3d7886a933705a46c190d90c322bd24c8c79b0e5125e62ff85f721c125ce4ae895f104f21e441349618bf6180c8704959812a37c24abc0490d16167413385c107a24b2a4aac3770406432a4a9c7b304364cda278c3ed0cd61eac321851b0e721a4446c886510f213c44a0c1ef08650e0e1c1894092a33efc75884151f99193e318864e92230754488494f8e8e4b223c5c31f25e919be337878a92031d1c480494d8e1e4a3a30cc5d9212d0d861b0861887030e0c85e42b787020ada4a5cfaf1f520f347d54949887a334a4a1cfb11f52108475149418ba2166249fd0451dc2105482e42dd843e0b7249ec62f080d24ee3c48c8c926f16a432e49338b664a4244dc89b109d24a628e852919e1249e4938f05093a3bea493c4a1093e3f0a19cc33919a924963d98be92599174e071811684ab174c12a48758f663ce434b4339867221d2170d117059e0b82327c5d30c9d248e7188faf04ca3d02049c21b0282024a341c5d1087a1a0a490ce0d07a63ae248fd1872609247602691ac92330ac448b4143824212640a1491784ca36d248acfdf09463bf2488c037095a465a487c01125c51b5e35586d692073f147dd83cf1c7123d67e28e3907a23f6a479ce391fb609947a344438b52184a04dc09b0195033622180cc91c300b425188e091cf01240238f448d031b1434048e59f8a3eec1e68fda91a73dc41518fb4853f0a7c8468f7a9173086c8f748b7a43e257a289c513197d220618f893c90eb330c2928ab482b71ecc323815a90d74b442f3932e8d33179c34c48439e4e125c78b48419fb23eec7e488811fa520b67d68fdb0e323f7a414c7b302b5208e10b8c4287030e0c1c083e8903704dc261480da36a15423ffc5d1255113be3d88add09dd1ff62bb85390fdd1fde1e78ece8fdf18bc21c84068fd714f43be47cd84421f3209acecd026a23cc211841f20751fa629d826a8f9b02d49af4247809a091a3a0c6430ec51cfe10085768e7b14ec8e246f981ae03545f9447d8a862d0423e91708de30c941b846cb8442429a363c8df0ebd1a9e85091a882fb1ec40be468d8772360a340c13709150ede02683b68c9300bc04145e5a2020f122e4c2d31435165e09684bc8b0f43ac9ab84be89db18848d644e986ee080418a448184fa0dc223ec79d0fed10d63ce87a116cd0d063d287a1062e084c21a834088f716c432c44358f4a04bc73643ab83323a4a1d2c5d107910e8e20a8f1a870f4044345900e867314a42878ace866f0c4c02242eba052406c1e98e4c852f18c414b42e19196116a167c2011c4909462c48250857f0e1c68742b7a06217441f442518b161a0a121c6e50f6d01163ce87a5008906ee317840a83731aec89d41b18136026410941a5a4b603220c6c7a505760af4960418b8d1a273a0c0d127019105e63d2847f0bda446209ecee705363e72080c00d001e03c202cc059078903fe318829280d302941094045a2c2096a00ec67508b9006e00e800700360afc50d82cd146100765b9801b030228bc34f80f90036011433e912306a600741af8069144e449c003879d0f4208f40088dad05da1b7436387b708fa142c07f4069857e0114891801d06be11fc07c822908ae468c33986750036001c1cc881b144a1a7c350818d1c36483c72d8e66803b02bc022867d0036060400e909b146a19945178a270ab21ea449b88a1144206ec511401d83020afc022867d08ae006c0038a3523460c6433a8665145e289c32589f10f5224dc51289e5114628a450d8a21043602e443680dd0dee3c346af83cd0851006e00d912700d2007400d81610089007600e806980d204f4057401d857e006c022822b06ea)) (q (ReplayFast.packedGroup 6 0x43261958086a17b075404f91dc82a70a740a94fcf8d3e295a48ec5c712393ede28485030e8e1552755ceab1f6e10847e750b582e638e2853c5a90cb142862d38392a13f1c1418a4993816639d239bc02713251cd639b873511610d9e37b83668adf1e6c3c04367863e15ba17ec3670f5e0bf25f8c7af0bce2fc217ec66b05f911be11086cb016e229c3ef8db487530ea423791aca12f19d43524e2580361a924adc22112b5250619080ae90f3038c712486590f221941f6894123651b1e36388a2a05301b412048c5816a211244fc731015d20f644f8413107a2312810d021079a40a276dd245212e40dc20d8ece927f24fc76d903708323b3a84bc413212d3b6e208841f1db5425e2108eda99a71c146695095882a3ab272ec0b31d59394e7298e5d082639a2846c5a50546194488988aa9327264c03b42478b8e091a83acf5920963cc424c906e86af1e6c3bf415b8cda0b340ad41f986ae07e2696c21d00da34b208dc7af01ae19ac16d85e9023541ce18482588b1f089492e40138b1e004c11e506d844a0d8c1b950698cd620a2832c3590ec5416e8359045092e41ea077c0ef217d10b621690eb0266431a81dc32706e140c619387050626080480945f78b12164c2fb87b88a6314c4559502f8f4e13f480e50258ede1e9a406c80d0aa9408e1149012a03b29a42454abf887e0402366c1850a520d5405c86cc8a1f143c2948521157d402e8f185509ff71dc495d4ff98a4e14845944ff78c4e18a43d34b238a462c8a6d5c2c70586080c6d580a09e373c6c1ba4ff58d721bba7f9cc5b15fe0b6c4de4ff1a252166431682c49fdf4db45184fd58ed21dbc2634fb58b164ac27d8cae70f4d3e8e09b90d89f0f058c56f4f7f8d72122a7bec6d90dbe16627bdc2030589177e2ef907c9ee31c0c387832c9ed74cf48344f558baa1c0c1e44f459d2a1cc27a0c27b24f53ce607c823c9e5b09748904f2789e6130a78fc0f916c9028631680a09e37080c1634f198c56402278bc0e501be102a786cf4f05623e02783c02b1e0b16842e1911c9dbf359c06540a19b460a4405082c69d9b1dd423d43a58cea0e92765c7030e5d3a4e07182c6810700cc0414e7780820e6a56fc70309bd2426323852910e90a7e1a982a112120a7a4c1c0070d4925a656f8e77130601cc4b44e7780e201bc4f94adf95be26740368a089cdf1c3c9ba4e6d89e61a02730cfe91d6a0a8c7be43b5a61e0ed2588cb11133939262558e4885bf205c41582de92af008c4ab440d8c6613e42064e5b886e2be2726c0a308761022721c53b029d13b627c89a8885710847f7842b1e0e108c7fb85bb2355139625b803e873b4bac21b839d001a003c95383c488571394736842a848b0ac4122442b883610ac00784e5073a3fcc9758ff089cb10ac26580290836396c2548e611746393427683e309ca390a276c5c10b460dec04581210d563fcc1f180a91c8a3dfc024823109d939862658e5b096a3fea215c4cb084639842158ff489cb255c7d1442b89ca10ac30d84cb0052106c211837f024239bc0248ba31c9a3fdc7f9859d0b8212d431b8ffb1efe1aac118808f2359319621b83c489cb10ac2c584e4885710ac2658e5b09523fd2215c4231fee16ec21584e5a6963912215cba30796132c25a8121091e106c73780491ff63fcc726840d08161704272842b07664a946324e6f974639b61ed8ff09cc312a47fb4e5b88463fda726c3e11ff1392635c84f30915389612482c684db086405a826c965b0c7c5964e238a3e481a629c58b18a5386e89f86e89c0b12d42654dff8b521a8c32c4de7856246da6e9c4f31b8928ce2b28a329b6f16c432e4d8b898e362c2614887896a07a62db839e821313641e44103820607a408444a7a352129c44388a29b6b0b2c06a81048e831eac3a04dada2721eea6d5c35f06e936a602385a11adb0f4c9614d558b12164c3774069851e0284034424185b6090406a866d11c6479c0834d3f864e1c143974a0d85a619b43d9932f1419256e3d9895b1419343e61c8a7318893436315840c8c0b17f430285988c2316a4308865899ff400480584991e1133be323864b19fd18462c8858b0c21334e30483290e5d1ee68b886a4848b1ee41224ccb8b8617ba662cf2f209212648364cbf955a33142958cc0974701045d1491d845e24724abc0fd12ad32e690088aa990715842b38cee94cb1e9453286a498cb1aac23b4c6388ba10bc22f485f90be0a220efc193044e14ec0ef4c5d84020dda601c70309b51b6e37186db0b311b3610d86cc8337066c6014bb5805e2ed2629c5950ddd31460c9822503b9312695b8df486df08a41b74c438bce37ba611c3271d3d306e3a585990806141a609c20306ed303635b86b91aa90d360a08d60833b06743a9834c918b231496b4c0b8b6e0e62603c901029d300e0cb801e98032f4c6f54bf3801e00825f8c31f1ea92fa610684e28e9f0674632474b8e961d3c2cc43d78b4e0f5a05dc00f0175030e01c80c297a712846b04bd180560fec87783908803157c2ad80970c4a10025e1c5910cb922661fc889908e10fee2af855b07f514d624e8dea88e3156c2ac853487af125c1c983d70ab615743558470976b027c00f4baf8ab6157424b86ab175e235a29ac75b0a692ebe1eb847097534a942394ba38b760e721fcc55f0ab6187c1fc43af8abe) (q (ReplayFast.packedGroup 6 0x378c99080ab1b4a1ab4025817111c240e465443e5806a128c016813b071202546f685610ac6119c86d86d70986153a1bec035012e169c7a08dfa815700d404a8ded08ea4c846fd80ab1b4909167a080968233320c04b40359b82025c01a85610ace0f8c1f28a6508b502ae2d3918c812f1b4c289827d04e237c43498d730ca6091401685a11b260df404a8ded012e11d4289825d04fa1a4c1388d73048a364c6f885a1005a0de4117865304221e9416385650ac602ac692849908d2315c62a8bc108da0ac468b84cd1a420fb41f991bb072902ae04a8ded08ea1684016861a812f144c12e827d0d2609c46b982451b2637c42d0802d0712194c10887a5058e139c20c8d29015620cc251811922d612ec2429329268e16544598ddf012e360220cc51304fa1a4c1388d73048a364c6f885a1005a194c1bec48f106634a2122cb6d0831025e1be822f012e091220cc5131b0e08443d28271058e09f46b98df10f464a2c352841917920ac46bb88b30b1644da3d1c5131b0e3474108827d040a158c2b381171a761e8c07e9319138226ec6dd83ed13711e8e68e8d3b1be21e941088205022e361c352841901fa2712289d1c7226637040aa8df11106055489c85131be202546f6820f0f4611d49908729065a0c5c6c9823f1a52350c6fb895719e9144e89981550d26139c2b285670a2625646b98b9b0986460c1f48c2a8a27139c899851302aa1a4c4028d289163164c376483384c220ca402cdf104ca20146c9488387a634a2419c3d3106623aa402c8050b423702402cdc10c37194c1e98833175623aa25dc0fd008e16841e9891912ee105425d4613801a48322dec00d04ad144e289802d004e3452289cd59004a3472275c5cf0c25139e88284ea890f0c0419644199b921a2c6c343f181ae19ac32292aa823315942b181190242121c6f441fd914e1f7c8a0409587e2449c04a85610ac607f462243f1812a15842b19350846708cc292851284672ac42868aac823f16542c6865c812b02542738dd6812b02542b0856708b610446e083e109ce375c2088dc1012a047c2b0856708b60f6c6e7411f812a15842b3811f08b60f8c694411f8c36139c6eb84191be2025408f89590d264d4c0128265045e0f44024837d0ac2159c23080f300ea1f2485c90a925ee2b141f782af0f6a34dc09092371b1e0ac46bd411f8d2637c41e880490c36139c6eb8419012a142c012813b06fa194c2b085671a8637ec23091590b3e03cc2608d932642099c6d2807504661ab408f87c90b7a22c41f887b48c37139c6eb84171bed139e98d91768157011c0248cf4812b02ac2b38563012a101c6eb40ab8ace158c04a8407082e104405584e70d4634f46ba8dc889cf02ac20884190f4a1a9427385610ace4ccc22e40ab8156104420b87a51b920f8435244e7a51634ea055c419015508c600692d4812b352c3158dd70832350c6a5862d1afe364c6a5809526661fec2c5934b22b20f6c01d86a31b9e165469485630aca2ccc2468de30092031c04585630aca2ccc246837d0a161a4c1188df10276009409084c10f8225644078de6812b10446a586a31be208443168f4d0b22165489f861b0d0a35dc6c384e7046210441be86530ac215942b383c108ba36e40888d1d07a2099c40282b1012a372c2cf92c7117622bc35586ad1b7a4c846cf480597c2149c5f344e78822352c3168d770462361c1088f4d0d4616442ca913f0ac215942b18457166612346de84e7100a372c4ac82b117f6149c5fe480586fa37c4329861b0b3e1aac40288831a021a4a6a5d1771a7a352c8be8ddd082237228bec41d082e36ea6a5c58b0b2a42c43dc4d3d9a7a352c20c8ddc9a7b108c20b8d3ca2ef158c2b390f31bee108c6a151718f5a47ea8b4c6191b0544162d79104a2c716ec4084d979b2e058c26e41fd83fa30fc28d8c6685670acc3c891cea2bb108c7e0514184420412462c529118931fe0ae815f0b7d18de2d586ee8a3f017463f435b8a3e0d6a054c0a90c6e0a4a076c0ed003d40161109004a20b09f48824d9789b6360c38382f085bf0a6c16f8d96876745041d94477824211da8aac7470efd453e7f886a490cb146c33588649213086c4844ff18f421caa468c5370aee08048da45f5843a01bc46886988b7f16fc12345f38b9e16ac86a8a570c6a16622bcc5f50af217ca4f7c5d113dd004e0098ff09efb004c7be45f7802617da8a6c0132301181600986048db7004c36d4bb580262ed260dc01318351d2e009874a8f73004c3dc419b8026066a060c01301812586009896092f3004c4bc470180261c025b3c01316cd1806009860088fb004c23e43ab80260eaa33cc0130cf1354e0098d529a67004c6995143802649d2894c013225144fe0099188a237004c8a750e18026446a0f2c01303c923fe00990e08cc7004c331401f8026007a2ccc0130b311d7e28d866b0c861eac39c886511fe1d7a88cc1552207471c3524bd1882a2f423f5c7470fd52cf622b8b3c831b06340bc41098baa0422029c27300a5280637f8a00a1f70274573439d87b60e7286ec2d726b1012e2ad804aa19f0da48b14eeb843e3baa353c2210d4d266610b899882f318c40bc42fb8f620bea494c52f125143362d2864c98bb02dc32391688f0f1474439476786560dc2187cc5d061d05d610e806d02e91d963b387870ec9) (ReplayFast.packedGroup 6 0x1e9e0078da2854f29cc63b82d9139102961a280a51b450a9699d8c308533210c16c8fee83171dc40a1405394d20a643d3818b00a616bc87f90f7001e24e407f82930c6a2b3c102837080a70a643d3805304df2dcc3524053853244840c588830f4e0a648998053156a08ec153405380a6062c44187a7053244cc54282a5047722cc2c590f680a70a640c588830c32014c14c913315e5062e14c81550f4e463c534829918aa08ec4b187a72266062c89c82a6847700cc11d80f9229a0b1c00b826e94af03e4163496392c61e9c8c74963853244844b1818b853229a40c5913922421eea4b1c7a7053244cc89c82a491070a645348b188f4f0a648e3436f84ce258a14cc48111061e9c14c893914d20dbc52b82990f4e2db415282a797f633d2152c2a7054a3b5470a83d31dd9295e44187a7053224e45348a5706df00cc13d823d0b160a4c1b790e294af2ff414c87a716da320a14cc8830f4e16d411e800f246a2e6c3d388830b6a08f4007923505320a9474d488386e209c452b47a78f4e220c1b787a7a26e162c3d388b30b5e4a2c5b6827104f62a1468e8d01192e2ad448b8d10950b0a6415392551a2d1e9e89b80f90072359c063913701f22a14749405d80ba1e9a1d5c207075601a25f3c02b12c52ad66888d0117ce0f4c55a4caf9c563e6479e89171f1d1d0e33087430b312fee5f382a91d920f4c7614be7a0560f4c80f472b8e021caa562c0b9016e25f2490c9211d7929a65349133227208e489081550b6a32ba55ac29d1f1529a65628e9f158a2ad41e5827d04f62db45f38caf0b6a08f40078bfb246a29a25fdc5b517f60b1c8658a1097cf2db413d827d156a00e489b928b0b1603e46908be7116513362a784cd0cc1042608483e897cf3a4c72b4ac589022f9c1b88b6d156a0f2c195827b003632bc6928a6999a629a45628cdd05363e2c48b8f849a4b16d411e800f1e3648d2657cab50796320e6578cf519063374154902b122e407a690cab50796345c64b8d111a02245c68ecf8b053a40aa68bc299054e3cfc7cf8d159c5a245c7c94d119ca20a747144d019f0a0a7480f4cf59ca20aa47074cdd9d92245c7614cd385320a947428e9d1c12245c74b4caf854e0a944acce151dda3a3476a8917922e0b344ac4c979e760a747ab4c839d120aa47ab4b9b97363e22534cf3b05363a2233fc67f14d12b16714829b1c1d2ad65628ab497f70824101931d03b52ad65fd912317fa31544c28371238e24e43528ab5002a03fa62acbfd22461bf433b9102984b16d49394c0b8b1209622ebc5d720e52ff6138837097f744e41388e9f17cf448c0644be182e63cba5d5c245061a153c2cc4b9b85363b1a5bed18307d12dbe95083e896c73edc2a64ac584ea055255ac27104ae4c0c2c48bfe956303e489b4a8584e20dba3fdc6771ace1fea0e2c1cf038a0462534c7a101f2006c3138b651efa1caa4f7c86308c1245e4ac82d9122d1fee3fd845713dd29962e0896294af0dc4195801b1e352946222846093df00ec06349dd860a1f9a4dfc4190b31258e2d0911c92b3011c2e18267004e168440485ef05962dba475d099019123862d49306919f2f0c30748c78c12337466988bd8416096a45bc1b1018d220e74f80c890af1cbc39885b10e0121362db84af1fe9210e4de896b028225ea174c0af05d2286a419c77106f9201600c914c8fcf091417847d58c66103a3d3c4d921491e962578c0a8f4722dc7fe47598b66004a392c4372305016e02d8057023109a6024826907a205cc01280768da7169c8c946bf89461d6489a90a08d271a4c35f8f29093a3c4a35fc49109263c72349c8431e69194e3a4835f0f0111b633b82292246468c07191790ca6046423690c30d4a16242c8820b0ee21982329d13d2346448c33b8345014a12ec6d18295231e1c94567461b86120c1c25d80a5023117ce38293608b5b08940c8835d03b516062c08b7d16f1160664b8cae8aff102c20486330a09147e373851f0d6a1adc35081428a3f26fc37340038006147a2b3c0030be5159600189ee8ac7000c7e7456180062ad22a7c0031fed144e001902e89cf000c80e44cd8006409225dc0031f6101a60018068890b000c4b1447580062772236c003150906c600181b088d3000c53444198006295a1f2c00316c50e060018c2486fb000c2d64263800615fa122c0030d7d084e00183808263000c0984211800646ba107c00310ad082e0019160840b000c88641a3800643820bdc00321a905c600188bc828b000c46341278006049a0a1c0030f4d04660018212812f05044404095800606f4463404b8006147c1e24035823a068c0a24003800600d41c485670aca025c1e593171b9e1f545578df0800700d404b8211041e0814105800307be0f9c6e78df10ca616840258de30d26050c24c80bd1096213485490b7012a25647a08a5104c6454418f8246812b02546fd40ab822207540644095806a125c2d080bd10aa21443f388cf07c9012e001809707ce37c41ef8dcf1a2200d403180951bda15842b2856308ce11d46b793211bf6358c6d2802d094602f405586ad1096215442888e110621f9c4678719009605c43ac903902ba085c681858102f5000e3698119048a350c6b191050005091601a802d012e018c2b085631a220df41228dfb09464284425885510a220c43f388cf07ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48c863409b80a6084c89c913701f2497c893933d007202b400083530136112c91f890f0b061154050816b0212048c0a187471105084e11480390002014c1098a79226e1624050898f017e198c48689a980060f1a4c7c053007229e41099139000244dc2c480a10b1622cc07c925f267a02b491f890f06ca160c3f383510ea62014486caf3241520160298353078a27fc22784c3100903ae263850120ea03aa109c22900a600e453c8455089604340509139226e497c2c4858b0b1a03e486f890d06ba02fc0ec86630e22050c898850304260fa2490cbc7177a286c8278bcc921b014c01c8a79000244dc2c4858b116603e499e80ad06a648fc4878365028a09140b5869b11070fa426384d5100b41d456182cd0fa32fdc5408bf9199e2fd23d3c01901e11d3657682cd16091cce53e82cd154d1bf60068015221208f233dc22303b9186e3b98747135204d22bfc30d060a0a0a16ac77b08c509662bf8134804300f4408858b00420a4a091c77302850286089810d02310006050800100a6096433d8677085e1a94888913d1e9a186c10183770612050c399805306a61bf409182d51392270c82789b88dfb25ac16a89f682472c0c4c78123161119ee12c8d3f0142000400d91990df9186e33b86550cae1dc4386814286271e6c1a18312858f014c16387710c350966050800104b1186e16182c500ae19fa12cc239046e162407c800d04b20b0a163c9ad1e3e2a0a15ec05704b10286000912101410ae62c4804a834b003464140a1834a1eec0508001231e1bf20d2c1a500a643ec15c9013064e24341f242b980020ae4050801b0d4a1bf215dc36d0c350ae60d2805301c608a4811801b058e186c8d141a58142069415e86a500020aec37e41a585720aec04e81a4857700046d642b98142000415d86a50dfa0ae402990fb000208a433d923f0cfd19ee1ae81c30fa204642c88ffe8baf08dc11c800d1815028600080530c5a093c3b8835f1b46005433d930701f2050c05085d723461bf22c1c90f0b051ab62da86608cf719dc32b867b14c119fe10582588cf7050c105870d04b109161b285510ea6478c12242958f7a365a000c001052a3d34101837704e2444231fc49f0d2517be34984a320a1118e1018209267d110631483bb8e9a166219cc93f20ea30e217aca330e161662153cc15063e28d2152c4a31dcd0a661dd85da852b000433b80530d4a16d414a835f0f4e08f214ac677049e1a92146c48f09ce41d2127c5b5261103ae54f8ca31942333c64f40e787d211248c140c395e62732000c00101ce030c0758cdd0f8e27ba075c0e701c64664558910681cf00cc1398f390585030e000867f00a6278c66e8283049a030c92e81ff04060b1407c8ff1225203ac8a283648187468c00d82c501ce030c69040eb803619ec7be8ff08003014c000835d01d600cc139880481d700042c7805306ba2fec4f1867f0f763484029800106ba2fec3dd8b6d0b1e449c112867f04e2485c220880505ea003c01e829503ba16447da80eb078a2bcc15240eb879602246ce8882811333d404482a91a024222044ced71dde245c70b400193c619fc157805316da093c14682830066295c11e88050406038c075859b0b720d7c19f925d0112020c141825d0796405c76082a700020aa47a9900300560e4c42590a924760f7c80340019d0e3adc75c8ebd1d7e08bc2e186ad06f21a2c2f788bb118242a44578853000218fc1c8428d849e2db44f1867f00a609cc126828d0532022469e85b9047a003c57382bb05721f1c19c9017028610643819167238642fc231433992420a9214cc2bb0fad0a3615d824d04e6093c3e38b6d13c619fc02987d7011234f499c85b9047a003c0088ae71a42497476581ff028610641f491830e4a1c0414683650ef21b8409a8c1b0532456c6618d29184a331434583389a7b09cc15d87d7049e1cc4044824f13c619fc690d0171a2d1f5e3dd80391dbd093e138832b242e006c749824f0b72106489d86ed13da1182127c271241e19fc12782a916da0abc3eb4d019ede415c48b8e708faf39a47b390490fae41f2127c32b003609c4749921718c619fc4f18053241e09c4195801b049e3a4c16380e7097634f4573808916da0f2c690829909860fa423485651a0134866908e811c0e245c73c4d3d80a6006c16380e715ce08340449217228e204409685890b1a1c4469e8c8309b934f65b683cb1a773a2c7088ecf122e3b8a5f0cbe11cd134de76e8e10924324841548e4a9a533a041548f369987274416c8cc29a4b00e472b4805847a162c07c880505292fee5fd91369a4339cc1548ef494af00cc1398a5704793476098915a9a23344476e8e0c9a2f3aec688c2a920213406269871099fb02e445c43a387463c8a67bce791d06104c73d4cf59ede0aa47474c259cfe0aa4799467f8b6a014c11e800f184a337433f8cf39ef60dda66ec2710656006c1614c25984a0d7c6d14cd3894612848224c979df20a6c73e4c838aca0f12386c70d0e12166262acb33018e05ac0d846338c66050a616c52112890b7616e910e97fb2a2461a8c31185a30a25fdc58b0fa12e6e8ef80ae96e71c8c0a14ac399fa2b0c67b8ccf19e52b3e05082c2956b18b42cc4a8590c6118a534c01902d5258e43384c6927347dc230424582860d44122871091070a9c4de82d918b5) (ReplayFast.packedGroup 6 0x19541488af3195e0a6c69d41bf8aca0f1c383913e8187008400080530d3e06fc19580530002008434f81bf0186158c91841bfa5760b52061c19117460ae40c882c90b6a19842ca862b05fa06fc39e8815263a08f4579801109160224000907501860b2c5ed41bf80a60d740c8808900020d4c57981bf059626da17ed2bb00421a7c029800106da0c9415c81430b6a19842ca87110c560b240c8808900ba134c16b843f25164c7408c84c320ea071c4de893f05962ef2164c053000200840c880890b6a0b2422682d715e626dc1658bba85af4af412b42c9a576008434f8053064a0ae40a185b50cc21654388862b26120d940c8808908ba0b242228209041a0d443de84dc8593014c00080210d3e0c9415c81430b6a4aec33085950e220224315836509a61d3c98e84c320ea0b220c8c0210002014c0c887770ee2195c32a872b0036050c3868939004202240c886550cae014c3bb872b00360d7c3b881430002449c3bd844906da2db411e800d001e00440808109260a04640cf850108d244fc2ea83e883230084000805325761a7c0c882d586ee0a0c48685b503fe0894984830d06c906465b680210d3e014c000836d064a0ae40a1832b08a64aec2248089263a16d411e88830cc20034080859502121c4408c83e900a626c41a984d320ea130c1648191137a0b2c0df42c980a60d4c4de82cb10761f4212dd18504b50ae631486ac853b0d1c148426f88d2456a044c021011209bc044806900410226010808908a20004029835325160b3c88b869f220e115c22c838101be48d412b8b6d0b6a0b542318af3047208f433084cd002218a4147c28f06a230d46178c17184e47d4512428f8afe1f9a044c02101120a3c1374179845205e2147c08900421a7c88c425799063fec1e240eb808e35b2044c021011201a204dca010d1d0226010808908b2114422b911700a600041a9869f16da4c742da823d001a003c0089235260a468c92f832504e21f9c04d877b0eee1dc4283814319060a345798257227e1c2c657848d053603aa12bc469098a24fc646409b86ca4aec22083508113008494580698d4a497c00d40218002263c01091270cbe014c1ae822501360004167911711960e0403483d50112201411c83cb0b12095c14782a9053a1a2c704826712e9022633e8088837f2f34490873b17710226000898f0042449c32f805306ba089404d8001059e445c88388cb070201a41ea8b6d037e094c40282390796162c1478f1705520a743458e991d2e104c04441bf8042026c1128001059e2db488b88cb0572014c01091270cbe026c112800106ba0b3c0348b6d07aa09c40df82a9053a382474b8e8507a6245a15cc7c705062dbc22d41bf80a60084893809b044a00041ae82cf00d22db488b8381119609c414783cb15e6116c0df804b190607742c885930a761d52147c021224e197c04d8b6d07aa256414d8d151e7d0086000898f000200840a542458aca012a010c67d000200844c74213851e0a44007858b0479008601091a2829743743a640218002026c11481170042471c5b682390b163c5c0a58edb01130224590414b80024d6a010c2290002026c16780530042045c07091171196497c5b6814b048a0b2415c861b19062bcc10942c9813608a400082cf00a600841af806924be2db40a5824507aa045c070911711960b24620861b19062bcc18942c98bce0c4a122c09b222e08a416788cb08b6006c000805306be045c06f80e10ee24c140a18c83129e1bcc579873305920b341228be4859332546428c9d17c61e1c6554245859a2f545ec8bd717be147417e414b813608a400082cf00a600841af806902960f2c1388b6d0489052e04d805300022db492f801b00420d7c114811701be445c16788cb023e1dec3bb87710b6a4c7498281430cba1644388814b127e0ae20a5c09b08aa08a400082cf00d20fa426384d320ea28ac0a5936d192d052e16687af177a2f1c5dc86cd14f5008604d8229222e0b3c4658021100a0084899809b08aa000411481170042014c1b2865f01be445c11b82390022162c07c87e705263c5c1a887530aa204d457e82d701130b245f6402180a60d9432f809b0452045c06f80e1222e0b3c465800124be2db4010808905720c4c5798c830ea61f5476d40898136445c11482cf11960084029800116da0d9432f811701be03841898af30dfa320c1ea87530faa179c76d8c408043197c92f801b00a6000404d888316da09c41e5808908aa08a408b80df222e00840a582459a760a6c1548f9a82970d940548347097617b42c885950e22478c2a88135098e343a010c4550036220c5b68053222e00f4408814b029e00842c4858b025a3c5c12284bc85732fbc1668cda837f20440df82b8931f4d8c8d249398506082c486472b86561caa37ec6fd068e320a486c2830b6a4afa441c41922751e9e0a2814b0c261e9a402c00116322db411c858900962bca1eac80507aa3bb2402c29b05523e7a189c0012415084e5f282cd1959026e000809b04262614192902c861b0ddc100831302860c341a84213813619f489c409b9b36014c04d82131de247dc23242138072014c04d80c91de2031c112801518aa0fa41dc89388137014c99e8039015a00041148213224e44e489b925f0b1203e404d8a79247e032c2c181b1121a014c02e89ff100a)) (q (ReplayFast.packedGroup 6 0x8456c433380c6008422c83330b53281472f8b528b071c045094333a4be018c18c846d004227cc56d815d08b22b84572821f0666492457587ed224e229453385290ad915fe33b82548a1f1c0404187690285029e05384088977483c8d1446d84ba44e425d869f0d423cb422b8675004219c43ce825d0452045c78b913308da3b6c5b844bb829612ea262cb53015e3d7450240db97122e1450580db170512ee352825d238d120e1a1848488db44cc11b81a5834a2bca231c167018111063a3814288571e743c1409ba2d239ba010c09b0042471a208c48920e90f562d880eb16e50eee1198ccd1982146455942338a1e08ca1a2c4190dcd0d060008fac85331c2c14c430b8906431a174cf7d0efd0b2e2e186b11ba10b1e093813109850ab62c883c8854308e411b85890b790a462c485930dcd05ae185816a851b18d4148423b86f624720bcce1f0836406204dc0212272026c150802102f2463c11d417985420a3422b8021059e11b4352817922450a860108154853f0a7c00088d305410a7646483408537135c261428f8b961c42146c0212241095e7588ea7079a3aa2107cbe71d5906fe2dd90d2804300848914191905a02ba075c77114bd008692f8020814b1c0c0b540699efa3c3a010c069251601a4052802108ae2e8c0898451007229e400080eb226e16240258af3184e30d43258fdc81d701a4052802108ae2e8c99e80f304ba000435291370f6e166c0ec8583234609c448a8f471fb638e40758fba8043008403440a5822201a60c880a50b6a1a7c351845708b24c745d181bf0cc2153c314911700d20d4c00089f1047a004414741bfa22e00043bb877b140e26bc26389f1191a2a7c05c8eac832331c4052418d9ee63a9c1518fc0821716842ce8fc08153000471340a580d2026e000807d9eea3f741518eac80f30004730406986a60004142809b0c76029403480ad246e43ec15691790492207440f8837115204448d1827906321fec33b845901c6115c0508b3d0286055c57982ff146e31ec88f8c7c80d3026c03487bb059e0f52034c09b2346020403c807d050209dc8bc862d0bda11640548451246a006414e813f00021a7c08a893304ae050c034819111ca05ac383870b09ae166489f874f0b620d740a28551051a130c49d409b813619dc8bc91a304f21a9204dc4570002114411491a3064a06345af88b32502042c22c85910b160d141ae835f21a6012c481809a831b468c114814b0d4a063490782ce829729748d140539d4210ac7d3400180a6000410781bf0b520a6c0a5898507760b2c174832714220b1a174c2cb0296083c14d8053000206fc1dd898506ee080c16287a11e3e1ddc396414b853600040df85a900a6052c306801b05d2104413c82c3159e0d7c939441185d200040a5860d00360b2c679414b853600040df820f00a60b2c0a58847150a0ba6107829b131d0b2e0df800111c20a6e0df86a3000106fe000815505360cac10782cb00020a6c13a92170c1a06fc934429b85360b2c00082e904f2083c90b81bf08c10ba616581bf041e0004557827513c60aa469042cb841e06fc4c742a99ad644da0dfc1bf0002182c10782a904f2485c63142a9800206fc13a8954837f000455780010c162e8c000860b0822297430188110552182413a85fb047a00340df83c72622253421b820f1a2e3b6c7c182cb143d06fe0df844085530ba468841bf837e0aa48744441841e25b41658a1c88230084000420f841e055400043d5845201a21ddc611106646821d5c1d30b050c363d7871e85370a6c3e342e99a6e0aa45f042d584520b82166c94714350a6e13e8000841f000413e91a28137026c3cd80ad06a622cc05483450b2a083c8f18b9a841f1664388820f01360d92139c41908d2130a0dfce110fee3b620b8c54f0cb9052e2d48a47135a1dc423a413d8b52233a087c41120c103e67d190fc8137050c0b883ba8043180c89b4001804200048904069a46a029406f81188003000403482d50d4a03e404d801a81071c043944069800200840348033021e3892034c0210066043c00d85b504f601a40a583770f8e020c10180550cc21174315844480d3000416a8068821f09ec7a240018002052c010810f21924c5439840c1817e0302087d25f000306fc010810f05aa00040298273112e162c2dc829b1a2e3d441878bcf07aa4ad409e429b8002014c16682e9061e2f3c1ea868b1dca0a6c7cd42e980020ba468b429d8c6a0a72087c30d004200bc0a58053215a438c32488490421042e085810f005e43ec1d588b3013a050c08c85910b2a198c38843138ea64312186c1110041052e010800102960b54189830d0c461a941a3d20f22f50c3618982d5061a47ac361431380360b54352830d8002052c4c742fd8b62158c37742d598e200820dfd20f004106c62d892b28297115c01080810002052a044c1b10195011620c9230804300840448001037e1a9407c8045065608e2022c68f1fe21aec11c823d05060034818804485932db41f442b98ce21b6c44841bf8042022471240c3802a29a2044c0c3000202249b84191814a17b414e81190616050a061c0210002014c0c880c30eee1dc432b86550e56006c0a1870d174624e402980210186195432b87710eee1cac00d8143032208f4138800d037e022406191270192014c1af80010042) (ReplayFast.packedGroup 6 0x70408c46c1801e4a1a14cc79d05311a4e4e786928a5f14bc82d4693a082124c82a4681a10a413424b90708a23317c2888c568a5f14bc24e871a8a5f20ec825450d8a1a148c63643bb84661a4c1dd434b94822c4c03689cc86934b3c340834b06921b0494c4515877614542978acc918b087c83448ab8326140a299c533197d19463288c38906b1a0496790ea8ac30bbc41a856090ab1e6c3d082f48e37124c81e42a5854a105479084a320c519465e08a8f18b6316446289bc87230e443284709815e2d4c5a18a0314091bf63a585088dd32c7c5918b1c8d0f269c05a8a748a6316ec2988cd88c831ec456e87b10e35121609584848bf717ec54e426f802209ba1e1c21d0d0d0f061e083c30b224ba2304d0f11d7517ee5628b1080ef1f1c03b436f87a60dba03bc077156d13a621d8118882305748b84341833a152a187c6331fd501de03b86090e410be6000864080ef2adc35186fd0e420ddc1018d6b06e220442fd807707960d040109137047a0034007801110aa001c22e82f9129a13a418783c70e1240d422286e912ea10445a642f985f234dc50242f9800e3e0c3f380fd1c42391417c8b4290ab20f451b8a0a854b0a9473e46fd8e4235ac2fd807700021bf41e5894d120629a411e46fd85521c846b5881123620d0401086fc8f9f2a9c46b46fd80023ab451b8f830166279203bcab70d4601da154d1b1142501de561872105522d1c6b5825d00ed19067818ef7054639d230dc1731df501de000883d1d5a3f747dd8e391e8e00ac2d280471156204403b885485530aa439040778f9e28dc03b434186822a1432083410506186c57d43418d460d02320cac3156d0d0637e83410042391c3208fac8dfb00e40108685200240447d680011a4a031c7c08f0d013e1bf2561c60b0e41007600e86a485bf03f416f46419d7620bc3204ab785061c821c8d11307212ac620c87690aca44fa553d11321992a5e01c90d0950b403c72383d320012a0e36e86e50b312a0626184d510191bf637e900894fb2e8c8004a69801a0f1a4e8c47909a626124bfc9d1017202dc4bf49d1955a02cc4e844d789ae347218acaf9062904be09782f094cf114c32f4a61856e28041f44a5f80ba111252bc02108b928ee1ee8a50946f3eb485a8efc94670df42cc4315929a0f046a685d50629287e2d284211c9d2876209905c94270084064480d8986131c269880c9403050c2b28710823701b410e811a93e7049c8474175a3e605d2390c72113e61c8400080af18f22802390c1550e41281e502806d132d1c8663c873083471c840d184190c6d28060aa882c93ef16dc25a839893e725040218238936319b4414494195b2250450249af82660d3a18dca0515b20c6c5a14929859e427a3fbcf151e4a1244795469392522b02343c7a91c45074610387f6838f07440e3811889ef131c27b84c28c7f00045a641c3839a070c08c431d815e0c740578af7063e27da0d6c1ad0d0d0a6614c88fe8bdf17bc34984a10c7d26b60c989ac863b0c8418e49ad8a7e19ea4c7c00115b10e8e67b83a308361084788465b8b62153c3b4865a930b18cc2034983824e05424bac4c3098e362c2799344825f04cc097811889ef13dc246496da1d612f24acc7e51609255608f86ec929f253c753915d1f79253e4a7841d083e3aca4a7cfe308423aba424c8491d55251e3758fde92771ddc1b849399e4e131a499c835083118ce31786329247248c4d747d58faa34d41f2492389e607d240fc81f005a00ac73a49218eee448a48ec77708f52466629847a922f0f9433f481b8256206a486c00116910c7618e8a2092131c142a7417182e21ca2470cfdd1f92106c75648d383521d32467c203088921264248a971d652126209884891933b840d48f2a9123456c83a426d8f5e09b2206c1bb081a050a424c41b1d4d20f67dd8ead08423f720b1c4e109b6058c724483b892241ba419cfdf1f7612747ec481f9d4e00a477d41718b6205c240ec58917851046247841090133f0c7e884151d692016391854f0db51fee7e490951f751fde10081da812f085c04b47f183a63daa399c4210e651f9651d87f08fa300048a547878002428a3c2c5d5215d0ae633982b88d7f00b435f4035805200d23c1c00112111d5600089828e9b128c3f242e380020b8a39ec02719710b6616c8c5c8e671884846471f8f623baa37ec5a5107914a629489528de7099440440078002001a299c5bb0a662b02078c0f102311b56822904b09423c52366c4c3098e14fc24646c79fba3eec7ba90e71d5918fe24a863f20851ac62aa855109ee130a350cd0f0cfb3e74735907f20963da448c8fde8c6b14cc56a852d1581188e35d8a54833300640cc86d482a7011c2e181528c37387449145338a5e14cc67d42df85620b7a308caf31925180e3c291550a9901a62fb86a50ce201a22f7d0510bde40fc34945bb8ad2490c2dd45cb95e6171676d8c268b7b04c427345bb997e148c2928ab68a1f1eb436391a8804300848d1446d8cae44fc47f8a3288b31a3c0a1445798e20a0a17ac2f5028511464bc820485af195c287402188da0c9422c82d708da18242ee831900422d4c50280af0667087c19a86f716850b5e199802108a2115c5d1912304522d1c16b86a50ce6171457942d78042115c2288b47174616d416b8af286670ccc192846d88da))) (q (q (ReplayFast.packedGroup 6 0x67c18186750cee03c2095c00500c20bb43bf807d0efa0db422491050d4a463c11a9190800b01f412d881b081a018414a830706da10f4002812b065a121c1828303028619c433a867702022f3c14e8364860f075c1ae896c84b710341b68061052a01f434283cb08920c1c12e860b064a1a948c78f5f0ce6006c12d8235129e3eec7a38ead1e0e3f6a11ac4ad03ae354c11a87a6860f018414a807d065a448488283e90d4a0c5c18383a4881b10342cb807d2132451a18bc317231e026a206c07d095a018428f844908a6182c84c8375134a49c42a88bf303fe1034284451fa32201f2176c601134904ae095832505da0d748a344f59c763f8c7de8eaf0e663dda03ec0610b06147c1d487eb098e142c2248607052a01f41ee916509e901f614a84c307521fac233844908a61d5493886a5231e261423f88490a5e1d5414a807c8b07131c0648ef12131147e03084c70a161124229851f0aa2426c2c186078c161d5493886a5231e261423f85939092036e3298c1924222ef203ec07d01b5160e84d829509ea160c1ee91648b070a548c7852f93360cb228fc685079624e428f825d0c160c943aa86a5231e207c424867304b63f6c7dd8f051e8d147e261847909eb05543529121046e003415b4317a4e2039c18b42958c0e49c494f427384e613d2147d27f0a5d09566c1829484a71dd42b942158192073c45b4061a38e09ec12a851f0b6201844aa832b238d01862c1851f0dba1b843b487770b6209548e3832513da0dd4100820300c21e84699914304a5018603082f50c5628ec10a40618286164c500828f230a018228fd1c70656095409b851f0b0609548e38325026e1dc413e82148d03239c9614651903a047c50887110315164e1478a608b07095432f42a5816e07f212ad1c70c1609542c1869f054a0b5e32a82d6854b112430592bb119a0a949418a388b07182c2c986550cae160a2c9c60b08924aec152880514710a9630583e907920a662da92bc84ab471c30582a50caa195c22483e908a61a7c12a86810532195c11e8011001a4c741e485930baa098c56786930dda456c297865116991a4e7ea85648d030fa4442868084ab471c305869f07d20a9422486570caa1dbc11e800d05ea0952340c2f501cd194e5a58b49165e2d444398b448ac7298c315929d08150a968e382a50d3e158c46692310b6a44dc330862b1355158e305856307d10a968e388cd24620c94000845316b2194c2fc8b4d14e614b4825907b0a96155484c90c11de241d427982a48ca7471c30583e9000e158e19288cd246216d44088661098618a42b142c3815e28145a992e716850af67a682bd05850e963d08e6f062e05941d2465192ea02ba2fcca0b170a2e2c5ae8b8906ce2e022b9c77b026d158e2a784d31401148e91885630361085608f8214833318ac45f8407260a1d4c0cc451f88a64d3227aca81098e13d426143458b620d1228bc5590aba157c67342c58f420b12288c5f90bb20fa2286c86f11f913d62a884f51401136626c8c5918e614b461f44d989b230e42918c4489b314842938c5e89071a4c34044818eea246205dc0bb232e431c68643f18c1a1cc2177c2ef0a1a31cc28b8c6682a7097c0a943b38f560fc2185d1011405065e0cb830a87530d7c979437f86fe0ea21bdc21923a9059e1bd83b282a71a2c0a9410982ce0422237c5ab0a3d02560ff809483f300040fc443d8f3a120a1b7c02706dd0ee63338669115d0bbe2888c5885132df4141413f827e194c9394149811e4a248a48288828f05240a3801e85cb0bc44d782ee859b02d44d1426d89b2046209bd31d026d08561f48461087a0ee45004137a38e44b424080af0cbe4d0c064881d023e18ec378837106320dd410a820304da07d43ac8001026d07d65028b4d16a62d245a19369185904de16688d318b20bc409b81f4859b1ec41ba82150ae6234c45282e505e204dc41b81f514561e2c604426d815e194413686cd0a4211bc166800105ce4da455342cd91ae26c41664481903a047c24048d38eae234a099c2f105de04cc8a9446f938a2f242378b54958728ac5cc8b6125ce2e72240c5b516da31c432e854f0de21c4426184d309020fa254ec0b31691269e05b897a92eb2a744de48d792ea235c4d34aa7940a2d4c4a28b42953b30e462c846f17811a463d7869094a329442324057a13a03bc02b4a859e5641ec24d906a94a30f6c5284a75a042406a1d3c011074d29a6402928294830cac8904a03a5a62ed2040c081224117262b2929485830b0495042e7946217244b542c190c60b0457c858905cd11d63b484748b2f165c26349cf828228924e1c2070df921d63c88874936b0b0430c46cd84da26d44dc456b8c320fa20fec1fd0ad50b1e16386cc85330a6417a49b598822ef416989b084db02bc5e38a9318de30fc13689c28e3b1ec438e49ab9fbe1fec68744bd898e12f409691468a2b3ee47e184931f7912464d583bb9fa612447dd4233846614541dd49a7946225146084975943625145db42c190c62be488d89b50581249601e8fca923f386471a8e2f0d7e3902481c0a32609234e7d98efd1f4a3ab47ef88d31f7509562b283c884a720ec1f440578c32094c12a80570889235e336892481db03a4076483b8a9e1a0c0a147d3923e4c6238dc21d205113a63e984e88397215426f41c18396) (ReplayFast.packedGroup 6 0x63c18c84ef0e3e1b245a68b6d0009063e0108997140a057c1e38b4708922d2c93188a110e215a426484c508ce035c8d8870914e2278c597836b12be1fe40c783eb030a2d443a78b44878f00844cb85690ab22814037926305ba47ec2d483191282278c8d88b2f14e20dac06a9266870306cc232845d0cea0e04352896104710e060d9876f097906ce232845d0cea1e0429e877f0caa08f440880110366130a1a2d31d098d0d0e1068a5e859b0b345c0433b89c213743cd850709cd0cd64339122861f008447543098eea0d12181c5ab0ed2195434e841914650b8e0108004858f061c7eb40a587ca02920eac1d513e50b1640a82c394ae116a158c4b923ed0ab61f690d6853b07cc8f4429b86860d92149c0d50cda0b4c2fa428d8e0a244a145c14f1df90a061f8872084ff18ac6db40a1821a025405042738a8e3e520d8c92103610456890811505020dda12dc25b211501362e3804c84b7096c574904884b7107c20e8ee484b317341ee8c6484a3436426f82c5254108d60988e48846714dc23c88d10aee1e6c996421384ea09fc03b41b388d20bd4246415b8d3e11b20a9c5fb1d59051e73e8f21082a3c5206dc219016a06ca054c30904b5017692f805980ba441402e931d02b6017406d814f0446174c02c803d22c608f4883858b0bda3c5c1ba814f218204d419291270bf2343c03c405982b6017406d814f0446174c12e802101e6113c22a803f04e200f411e927f220e16242cd858b00b217b478b912d218204d4109800101522bcc47389770a2a323206dd12302b6017488b82cf028e017401e823d0b16056c5f980db0f760a4a06dc05d265600f411e858b22c609c40ad82cf222e123c12e80f3103208a408c88cb1e2e036c35487eb097a142c329800102a63d1a06dd32b22c60d9418980db0aa212f206dc613007a08f42c4845501b6172a0a3c381028e441a115ceb508423f0a0a3c0df028d084e5b88b8117120a745c3415b82b60eac02e41f583ea493446441f59e163b1c0d5902682b7044c1ba405d84fa017209fc795066904be20b9036819b1744066412399de46fa061c001018503c6254839e81cb000416140db88aa4bc2065c79d21f64662061cb5b16f62ddc9738a0880bb036c945805c8117038407282ad1e2d022626381c50cc60b1a02ed1230112036c6cd84c701b6044c086808900ba44dc2c6858b1b3609c492e8325025e47dc045891513e23eec7ec8533034202fc92d80ed11661074146408ba26e162c6cd8001000e3a4c459813e8113017406d91370b1a16246cd8353007209740ec836504520c941978021021a04bc04480cb0116027418985530aa2115422784c313fe030c4f88bfc818703cc00080c321d24054310828b102e20ac3f282e2818700845fe405d81b6366c02e84c701b601743db916d1b3604340898441061e16f483a863f1081017606d81d90ee601742a180db0072032c1388a1514f244dc2c58d9b0042028419280c30536050c332868304a22bcc2258c27168e2a2401080f1042e30c45dd815b185d03c60108a450f06290a02ec0db0072076489b858d0b16366c138810d022602240658a15064a030c078805d122a27c4615405d8002001c091805d09ae2bcc83a8b7481e3008422583e90ffe042409140dba24603c401080db16da258a06dcb6d045603c488b81f5044619ec4d691071c9a142c16788cb0ba621242d6821301b5054e0a98fba845703c40fa89ad222e19ec28582cf0446232c2e980010b5a194a0facb6d03e90136158804d10bd07d607882cf222e08a492e8325022e232c06f84c703ea08ac29b84090b8a27c40008edb169108ae114925d027207d6114811701c20b3c22a83e903ea09cc40682b683eb08a408b84c307d20f1c1ff84c70a16445c16788cb0f760d7c3f581230426001c2c941538fa236a405440f1a22e00840788a770cf6219c88b80f1059e088c46585d30342132c1388021224e16b42c783250426158409f800105f201e44f88fbb0d7e3e9209fc0f3169a2d64539867c81e3448c92f802102a6219c19d84cb02a616d419280f1222e0b3c11488cb022e008443387bb027e0fa432f80eb0ca2240c1af823507b217bc119863f0606036a0a9c4cb0042054c1158455089e045c07091f703ea0d942a9875319062bcc54c8581210107d68fb822b022e0384227845523ca1dcc7268c830b95054e07884cb222e09c418c844b07d208a4192811701be07d40a9836504b20ffc09a869b1a1e08cc83d43ff8c663c5a146c0f30d4109661e385ef04b230e20a9c7bb01e60d7c8b687b70efa0a3422082331ec6399483b90791fb2054c7cb41f586a6142c2a6855506be0ffc1e38441000e24540fa43ffa0ea07d21e3c4d30baa1af438841f5987207d45478c5919fa30721d2cc5b18be0d863218c3886830d841a043178f3a1dfa183c6370ed605ea182c565078d0c0e08b894f12061e2202bcb4100ad0bb604883fe85c329cc5ac42d58b1222c214ec5e709050a5642a84e284b7193c0a1410f883a043a053c4fb014d08d6269883a82f305e448d419f833e3b4c776841d1dd1067e0cf9053083e420a0cfc4230842413209cc02105c104ae3cd865a81e3008416a40ed9f823fa47d386bf1e0501f6106813901d90016030800507521fac03e912717e6184c176877f06da04ac40d921d090a)) (q (ReplayFast.packedGroup 6 0xf2c6fc802b07ae3782024d28b1a821744024862b0b420ec62af85590042165c2248453196e02dc4ed40499bf201246df85a70ba20f2c5e88dd4809316cc2e880491baa18ac2e5404987c20f6c1e58dcd0b664d2c2af855d08020ebc1d880491a5d10062d9885b10d210046be862d0b97172c6c845d1974636fc94585d10ba635022edc69f1421174e20a890d1b2117466ea8d910c5616d42e5c0070002157c2ae85590cba19842e5874705ea2e3c2268ba08b97157c2ad8559172211345d343fb882a0fec8778de48b8f10546ea45c5883e37aa2d6d115075d16862da865c8b3712742518d648b2f157c2ac845308922e4a2c9c7bf08e5160e015857d8b4a4bba1fcc55f0aba01241e783b0825f104c1fc410f821e04bc824427d84fa41122b7c06f02c247cc0bb456987ce11922b0c7e516aa31043258c7688df24344f84291852211bc4d48af28a8b15142a386ea8aa70bf404140c18182441a09ac135121914ae2958aac8a3f20bc486405b80b619fa1d2c3a51fb912561f68f20892712545428f3109263c9228acf310e323c020b9c7f719fe05cc731449f893e14520cbc0191da21bb40cb840e82c308748ff4133826645d209fd139012f289c28f91270a7a04fc620912715160cac05787af02c230e404b86c9077104fe19580af0ac2154c09f8c408ac3087c10b8ab2827f0c644868c3f027e309a2a9c32b0632020402c86c9188230fc37b90ab11da22a488f453d864a301209fc86b0bce04fa28fc325180a449c28f896f169224344f480c91cb9147e19580af18822d2448689b90a3e30fc973911f12b608fc4538bbd0fbe449c90b8a8b186e02cc932451f93722d24486822d0a8e23dc54580c9029e147c4c9452f920e14ae513851f828230e21e0c4370781099e1e58e5b15e5098612e912104bf23cc130826704be3d92130ce6711e609847104519a54243648c14515893a3cc2246c7ef087214e416142cd92fe0b3453842b785e21ef400b848d056d11d623a84648a0f1bdc38e44ef8b4217c20efc25d03bd0e0e376838316e513ae2578a1889bf2794535806d12f5077e51f807100e625ba062c09f086e031416181df0811073e21b90de82630b0c17184608113073c04f84f3252e04c47268595011112863458fe484cb0f4c1328f0483b708940ed4495950a128424a906e89af1b54669849f20f51346536897c899307b445190e5104513168908e18897b1aec6a744ad89120e7482c44898912417c2099046893704441f1804e8913122482f448d9f0e4be2244c41b1b363b8a04ac11107c6025491144878d46215a163c519058d10163d089dc87eb0f7c1fa43438f420d0a074c0e90809121608a8cf8834716ac0d143918c5e3b12111c5a50721030611180c089071b843be44778a6e15da23ac675058510ce06b818707da036c3fa8871111e10cc3c8889488d326943be86dd0f71117684d80c883f316d4983411d8f5607e201ac11d25b200d222dc48f112110d6101925c82634a5c27985951c9a122c6ae813084eb16bc13a43f5886e1c5a004c3d30b4200220e4c421039100264bb80090e790e0620981c8851300bc8684263886a4bec222879b17d101461de8c02809f192494d804f00a207120d9c2891746098c2a1876f0ef61dd41448657004206ca131d12705121a7c01089ed0cae098c55883f50701098e3518463051211d434f802113da117432b8bff08d2098c1fa856f06ea07fc10184451a1a431c25981f515122b2457943f58eee12f2131c6570caa098c22d85db07e911d61388469a36224ec25e428988d2195c44b84490042018435183e900ee0a2434f85d908d911a632b83970479118e010818088b7062c1b243f595060fd221ed0fd1756253219dc037018d0c468c18310803f007c001866319a20cea208c79f03a7074c84c43bb87763f620e4c02703910c0e2d8830308e9095612a8488881b3bf424f8fd88253106c0948091179509b6136814284df02bc5a98005169d07e6336864503f1063e3058ba3031d03c607884a904dd0fde42a84da87eb0fcc3c0866087e718a43a143c789461b4a13ac27509d50dbe30b917300ed08461f08ba283930f4c345859d00020dbc2be8390812b184c027800d012a072410843b984f601721bfcb43168e2d645a989970822281215ac43707d10a5e413866e84fb287483c423ba2520a5a109c3170d49078636c8604831f09f410941838db21ee20b3c06f1315048616a85b9137d03662ae855b198d01d644d83948017118c0f04005940a087c3d885690e2624c449784c90dea057c0028b55031e447c26284d109de259c0be926f114217042cf849b0d560f4402485e9004a0484438888f01b21f243f188dd00ea436c36b852b04764bdc0b3886110ba002c3df818308ee0fdc8d9423b88ce1564497866b244249e41f58b450e9e2d441fa83f306fd036609080250b8242e443e83b9115e4bdc23b83f301b210ca0c7c00516aa1c4c4a08a05063e2d0c4f18b2f0cda0dac18c815f0dea132410f87b10ad2156488f84c509a222844538821116a1f7c46a818f2346265a0c7c6af0cda0dac10f82d3244e0354506912b020e450415a861d0ff21674047806b024a08ea002c7b10e26001418c818f128100160108997140a1ec44b3806d15b21ec4502871302be0f1c5a38021132e087c93188a511d2) (q (ReplayFast.packedGroup 6 0x2c8499357021a044c7e5800f0d7604bc8af870f037a049a0dfc55f0ab232da0dec00b21261aec9ab810d022604bc346915e832700b46a08421083e37f2097c55b0aba15649358145086e111c0c941138016157c2ad855d0ab212e4259926b21b2340c6728447194904360059357212600b41c48d41021a04bc25985c5022504be097800b005a0e249ab86bb21263f2c006800f006206f438281bf0dde1d241f286330872102a0dfc00b0b6216ac70183d31a6106f61e586bb250a0b546328af2825f002c0168389021a3504210812e8327492c68141458abe156c2ae90d919c904be00593572126044c259812d825a003c7e5412d8d76424c8af870f02d2049c21b84e0824f18cc20541138abe156c93580d9196a044621b924a821b0f2c35d90930972374c7e58031017e2bcc86c83c0817f18dc942848d060d02f66a0802d00560f342cb40ab8ab615646668d0b159a02d44f0802118863422050c0b513c100b66df802d07962e8a04ac5cf0d46110c523862b03c2429a044c7750cbd013e2af855d08aa111c01fcabb196602d44ec402d9b7e013c005855f0ab615742ac85b7005a00fc2858095014202246548c9b194e30340c98c1b0cf207741de88ce8113142c6a3800b07b60222050c26b00590256016850b1a8e002c2ad855d073a025411381dd21da064c2238ca50f4a137204ac02d073a142c6a3800b011316dc04484dd13f213aa044c50b0ab615742ac8c511a0500fe027802d001616dc6f584b513ee221c1ed800f007e02241f5912701560254223853b08110256027800b0d921e4c3c6855d0ab2025468383530ec2143405040ab87ee300c96e40a18aba15646648517084a11243218d04812b4bfc0ed40898016156c2ae855901121de4480854703a2137468140898016157c2ad855d01121b9c96e86b707ee4bf497d80948113157c2ad855d1806022404a854a8113002c0c98d550df900fe0058887002212d47bf8541109900b600585b71a824d2c04483db07c2132c24784af005a344c68f8d23175200fa016cd611b9a00b442e85931bc102562238ce48113002c2db89f7073202246b081ab1bd502262ad855d0ab22a945508233154501d601e84b90aea260a027d339001501263158db7001500fe1d7802d1a5d00de31583031bfd00961e685ad0179007e2768142801704b46a0800b160e002c265800b009237e400f84a9007e37d46f580251baa00dc693803b82220a2201bc00b073a37342e080491bea157c97b83d1217222ec8488d90803f002c858801f1bde002c6fc855b0aba378435583b51b9a0f6c0df401f803e1304005849b1a4d007e0058095003e123c01b8d26803f1044089810d024e002c01d839b073e4b940ea844b08aa162c05f81bd0a2e102c00f4037807e104400580491bf2157c2ad855d1bea3644345804f1bc21aac01b83b51b99013e01084b108f2112c671403f801642c46f74037801601246fc83db073a139401f848f1baa37ac0128df4805b157c2ae8b94804b105c44c400b9b7e013c6fc85350016013c6f5400b809237e4005802d0049002e00583fb009210446b480891aa1009603a8df480170094027812d009237e42ae80ab1a72371c6e18d57022604343ad80371b0a049c0008151028a0e34050854900162e92055c0ab0af901d62d38074815737ac6c88089883a2432012c089009e36fc012857d083a37aa012c0251bf204ec2cd80491bea37e42d3839510a222742388dea811304ec02780491bf202242cd802d025e044468c80ab121904be6fc85a7025a01246a48d4500eb107403a8470815734ac20e8d30811304b469c81111a35013e6df83fb1bf2013c6938027025e3584055808907ae0f1c6f0884b09e642e487983f9086e3732044c3cb079e0f4c6e680891bdd04be6938027009237d46fc830b07960f3c1e98dcd1bde17344888de1092e04bc6ea90bd086e044c12c430b9bf20f5c4888de084b3029c0254089886e096405382c30aea000a027c3fb022202241e5804e815701246fc8df51ac2375401684a3025d02261fd8df90112125c2518de112223582044c0491bea0fec088802f1bf202ac6b0802d07ae04bc6f08dd501120c2a097c12f21de4a8a1fdcd41025b37e42be8401005610845d785cb1bf215f409684010056168c210839510a222742118deb1bf215f409684010b4610841fd849d121a362224ec4f30ab630f223cc4b1007d10066df840117450aae2af85590a2e11e4670414d8ab615742ac8cc908f23332096c4011bf2123c24e812d0a6a300401f8dc2825b15f42008df90ba2123c0968e771b7d04b624784a31ac204b415585a30abe05348598dd509e61fbc273414d891e1d740a642ab855605360a68db08ba317446df802b1bc210845d745d1891e39da2e5c90d1b1916862ae855919910ede2af855d076d12766fc8401093a123c5e9803f1b7d100602484011be915f60248df4880310041ed83e107c615f2211c42308e115f66e685cb1bdd10066df840107ba37341e5802b0afa212c85c840107ce0fe469344019bde0f2c6df802b080216822e5cd2712ae36422d0cdcd0b2f16b42be440188020f2c6fc85a717a2165c0248df90abe156c29a8df51baa13cc21084371969165e6fc85a717a200ac024855f0ab642844288df51baa22742108471086e37ac2798cb48803) (ReplayFast.packedGroup 6 0x8401685590b8a275a077cd41016a24340898d41016a0442074c55f0ab2043465b855901de043466a80bf1566002c08e812719820534280930d02562ec407441278ab202fc5268ab3000200c40a08d50823b156408680bf149a2acc018800b080610dc13f80e9175a04741a68cc0823b15742ac8cc90016053437290c7040e0a52086c00b009209fc0c940ef817e29c407780311a82043408e890d1b2a06ac6a8411d805a3504005841f0092064c6d98403123903be05f8031005a35042af8559157a32dc52980ef083e05046b2411383563652088c90d00623542086c0311a8206a40d78d6481df00c401683890abe156415584bf19c103ae3438b8481d300c46a08d69035637f205fc0310ab6156407480bf0326314466640bf806203a40f1800b0ab615642d887770cc203ac31591c5017d03a600580bb0eea16c40168d410ab615640748ccd082a03bc9498dd481df15642ad8d410042278405b8ba681d3002c05d853f09021dd417e40bb8ab230fc016812f1a8100fe0168d410ab615640978ccc806300b46a0800b0abe1564018803f01d203bc20a84210092376c6ad85b10eea36842aa81d7068236bc05d8c8b26120cc46bc40bb81d200fc01880ef0092002c6a0802d082a10846ed877525fe155405d810d0226112432f410d8b62201c37e83bd04c503be005810d0d7203a48af80bb007e00c42af8559196e03bc08883d9040e082408e844509a6110208ec6b922be1e8421841118016043435c80e914a903be01f85590abe32dc005810d0d7203a48af8111024e002c08686b901d2457c01f855f0ab232dc05d81110aaa075c66c850b0062070426a816901de11148498beb0cea067466a8c89023a2e12093c20d087e27e43754111817603a40188c06821b03a405d803f006204ec00585590b42330408681110ed6142410385590abe32dc26e83bf007a066a088c13b006200fc05d855901d23304086800b25fa1adc52a410d8e9e1564644800b0d921e4c0f881eb0f1a4c344558cd902222aca074c0bb007e00c4005855d0ab212e425980490a02140c3cd8207236a332205dc03f0062002c2ad8559017612e405fc049199902ee05f855b0ab200fc2af8ce90062112405d8ccc817f156c2ac803f19e200b465480bd8716333201fc00b056200fa024c02d1a82105420f8dd8807f00c4024844708a602ec01f855f0ab6390c65a40bb805a350400584150842107c6ed80891bb10126018802d1a82171c2ad8049009e3242024c13b0092013e721803e809324342af855b03d607dc0fd8cb51496113c2b789d4806300c4024804f007f09ac0a74031809e00fc0c9855f0ab232dc027803f032610dc01885a10ab2360c6404031886e10e4027803f0326168409d802d0712002c2ac80bb1b8a13f407480bd0e0605ec15f8031056a184205ec55919ae002c36481eb0f1a220452640bb886e013c01f81930b4204ec00586c90ab607ac3c6855909b6300c26e879b040e1414685888114b50126027803f032604ec005855b0ab212cc02480bb017a10dc26d84dd0f36081c2828ccc817b013c01f8193001612cc09d8049037e02ee2af855b017610dc1198cb481771cfc26e40498abe15742d08cb3088e113c64789d30aba24340f581f703f615bc524403f809e350400585b10c5602ec2598049076200fc0e583f7040210dc2bb82c2807f00b46a0855d0ab200fc2e28cc8807f00846a0855f0aba1134135803e8177002c31585b1009e02f435c915f1b8a13f427f82f508721a3c0dd8b65001e449c05d40bd8016013c08680bd089209fa05ec02d0016013c0868439017a044c31585b1017e1da417a41138aba15640938ca6817f002c31585b1017d043631585b10fa602fe17e8658817b18ac00585b1089a11ec03ac76903ca050a027c00b0972013c21c843700ea111c22680bd1bea1dd4315847a817b002c20c8dcd017a02fc6f74075809e002c25c802d1a82156c2ae855900ea332468181270842100c653844901b33b346fa4075809e10dc21c80d90016374c25c813b005a350436481eb0f1a156460183091bea10845268c811102335a027c00b1ba612e4086813b1a8200b42af8559009e044c03a8cb70842002c0b18c030d6a312203ac13b021a002c25c8dd30226013c26e820d00e9044e02784ed014e04b42ba81131c9a1fbc136412d801600b46a0855f0ab20b0c65b84211bea1dd431583b108f5044e00580a7117e13b41a8802d1a821b243c9855f03e207ac3c685750a7614e40018c8314ce37d42108cb11556321c65e811186b206d206cc00b1ba612e406c90d9009f00b46a0855f0ab61574672851719be32cc29d838b009e326206cc00b1ba612e401683890ab6157421b924b0222049c08980d9071633aa093c55d0ab233241c58cec82270f2c6e98437249613e420184fb087212e42ba8539089e13a41f2816524460a42088c00b0972049c0058dd3086e492c0168d410aba1564224844719920224097410d805a3504005855d0ab2424c9ab810d022604446e98d5b1f96003c093812d086e111c9258cc9025f10846fa412d814e102c45f858b097a1d42093c00b1ba6157c2ae812721b23262093c00b1ba6156c2ae8559086e492c6528e43194d0446005909326ae04342ad855d024e04b4935814502223292096c00b21264d5c089812c824f))))) (q (q (q (ReplayFast.packedGroup 6 0x18c80886a31d763eb46d3807b1219018e004900f04223eb431d851e8013018c00485dd01fa0f4c53e40fd9f5a0e1c00380010d4a2de2031c0fd2012468c00490111f5a018c1ce900103922a5c75d40fd801240447d6806307b60e0480040638bba018c1644009833640047d6819700124a2c75d400980021c8412e804301fa002420a8f190cb9065e0cb8f4f00c61c847d68007000209740cd900107a61774021802125163aec304899d0012039c2248511082a10f42b19008804b00941f4419b8086010411e4197847e17740318ab683074a2c808401f888e007a0b3ca3f03be059c4fd415f8b22162c0af418181e600049b2809516aa28144f18bf11685047e57a898682271ba47fc8b2b0a5a2c9a044c37d0aca0fa203ec33502fa197c04481690b6a07e408987050e060a04893865d0c56176c32f876f023e219c230806114a24d3c07882e504122d8c1cb807c82fb114c9b5416984a6197a0afc615031e183a041c67702d2463c2da81810106057c95d86da82d319dc0b4918e82bf463c33b815f02d316442c585950c5a242400984350579057e0c085b50aa5032e06a81071026257a054c14f1e610256000809502e22b6204ac0950d0a2b5c3909123063202a404a80070002032c4fa815f047e263c1688b3b167e087c2f492e716620c040be809b1671057e0b4898e81973a4c8cc80e305760cb2054d121131e44b43e380950d0a001c1968ad702be113c74987bb2332032c0544095812a060c56b419380022d520c1c00100422d5201fc1410a4a00fa0c0c2d700d105a6890815504bd058e12e816902c505c612e816904c2175c00381690e0a17cc193903120760f9405591b1053505a612e8154813b02744e789e682cb09741938a5d02c7175c130415f80023d845aa414d9746099a0a2d0fd07921754188413d82be4c9a09dc185050e0aca063c18f03661a941218468813b05045444099a24238f2018c8a1114e20fc3ef833d03de041a017c40d1f75009601080c907b60084017806107ba26941188449004a00e499e823d018e4344171858901320f2484c8ef10386471426a8e25108100be017844907b60f7c012802100ee460c018800f013202745098f4d0a324a8426a90fd042a070c89381b9098e20d2018c0210072031a017c1d300421e7a012c021004a1e7c0e9802580624a2c01283dd05721a92012d28b0bee00c40108025102a11342f24025a51617dc018802108ea0b0c00e86c3087e17fc858802f02761c9c2288205098e130c3a589ff004904ee03b813b00be1e6c48b4031806200845994031806202160c790f8806302140a2928b142605343aa84491eaa04f494f8031134a008484c8ef103ce3dfc420414d810a252494586a4828b0f6c8eb4085804208c2017c02f010904f631981ce827717fc0c780770e5a159c4da412fa27e1df2096c001168d04ae4868efc823b1f1c16141138a9e24dc0b8411185b61ec40368321021f0a74920410da26e0a7a077c0ef0ef22db408740ef8d7603bc2dc86ec81df1db407783e5022503be3bb86df0d761db40778b6d021a04b4095811d022231e2095c0ef068e043635d810d18f1047617880170f7a3fb456f83e90aca166415b83850c71044637687050652043439740ef8d761db408886df023a03bc1f2868f0e0a44dc11c889706521cbc13a892881df044436f876d023a0f9409686bb0cf21de43bb848303022db40958001047220440778329065e0c5412a84910d8d04ae3bb877902221db408e83e5224e120c09540ef8eee2db40c086bb02221b7c3b6811d07ca19e43bc848321d610b40778135108104b635d833f21ea006411d412b800e049e709828a823b1aec17880111d29044e1af928c822316e45b686bb0dda1de4087c35f0b0d03be3bc86bb05e610b4077410d8c1a4a12077c019081e1f542c581968007000c7aa400b8016433a074c00b24cd03660058802817f002c3e140bd8016200205dc00b0f3102e600588b481571db40a140a18d4604f204ad1c702aa1d52028c6d509ae127c79540498002265a01fc7b32616024a01bc10f04f900c694586df030500b632a8486804b07142a8400b804a4cf40054025801635040168031007e02846e680371ac21264239802510fe1efc6f7885910a20fe41db88f11a4e35c46fa83e7012900de005803f009200dc2ba80511bc10286005803f009200dc2ba80511bc2002c01b803f086e01242768575014e000c641845301120f2c018802d1a8235846fa8421071d01462798e4d046901268fb8036807f37546a085d3005900de016855b0ab2014401f8ca9017a156c2ac805119e2156c2ac8051007e32a40168d41199a107c01b8049017500fe2ad8559017e0144566855f19d2350422580a1199900de2ad85590abe014467484370aba340c05f8d4100160f2c6f584ab180602ac01b803e8093014405f800b0ab615646668893009101462ac8c3f00a202fc6a0855901720364010868681b3350402880b90abe15645c98d41005a1084074800b01de100c06c40ef9a82171c016405181d202fc0168d4100161e5c2af855d0ab22acc5658abd084203bc4c0802108962b444f58aa507162b04255920315362cb456986e318062b7c0288437138503be6a08559017e2acc07980b70d0d03a605f802d1a821564074810d01de1714559410d9a82) (ReplayFast.packedGroup 6 0x8b492e8a2b0142210c0808c5b008a317c10e8a6f1872190c58a85ea8203316c51580450142317c421821d169a211c57f80b30c8a0ecc2f58c47088e30aa050c7c70656053c0228c5b0202277c4c6817101410406195814f1456020457f40a180660d84781408182e20202022ca2b0a8e1f1c18c832b064e028404a82cd134601149b48ae316c2040c0ae817481431f1c0198c390a8e316c000897f0c8e04da040c06d098901d6110910f02760b72030c7cd187101163598a0e80670114893824f008a449c46692bb010216d45b6931d010a08f433083f300ea00443158033238a131c24583388067471c1958081238e09ec5b68061008a028489392bb004216d4466868f010a142c266823d002210140c78101089a051c330862b068601d498e82710342097484c81c7019e2afc5798b47123e30bc6138c35101225443d6803314e6167c1528680828f449c010831900020c941bf41018102011489385b50cc218ac5b68061010a0a6446692bb00ea1a3c11e931d238e09ec050818f004204041e282c3044e1fa440a8af30b7a41d461c8b7500021fea050c0a116da0184040802118c50286431862d008a449c356407594d248c2022c1c50102471c02281b30cae1954050869f00e901168e38325028e2db4040869f00420cac02280c90b6a4c7495d88cd0cc20fcc315854f0e220664028893f032a30e20ccc6b12015051e5b691c7225a020434f818f257610bc22681c5028e000409681990b6a08f41f981a4833329c48e3836506a60cac1928081004218ec1d390e30fce48d418980af140a265c5ac807b07862d420a3c0810042471c4668325089a44b41b28199019207140a387fb184d051e04091c7031e4aec2268021019207144f8871700f6095a040c1c50102051c23241c18b8613ba0a3c1470b62197c2d980610141051e89681c10cbe0714050cb0b238e0cac0e480a10096449c06481cb0366053c16181cd000224345a38e13263e10dc0a341cd819224541668eac8397012c23241c98096471c8e581b313da11920e2cb6d00c1070e2a786ac8103020402540738696070c039807112e1070e4c6806f13f9004e0099364815305b405441c18eee1984313877707aa148a08ac3e7090a1f1c08a40e181c21222030c08100c10546247815108b5064e77384212095038634581928103468c04080e0837f4854920413b83e6241203dc07b162e04ea097c6730f3a10ac077812e81fb16ec31a80fc8247048c5cf8643170106f64cc81f3200904f6163878f027906d602e919080671a7c3518685168e4c746358b6d238e00cc1388efb00223efc7b9825d1c6a3d0c2cf86f319960b2c14388bb05ee20c43f3919b1f4106c62ef8008835f09a48ab92c6810b2db4187928b004202145098ef1039a06bc0108577004a00720d7d20f06ed06ae2d78a5d22660dba08ac1150ad1009e013826483471b843f5419d800202cc10c900c811b063c3524035811a00d2052c0a50285060612884dc82ab1474219404d8002013209dca9d1371015e4318057242d024e2928093099215b208fc11f16022bea09bc0c91d6504d60c7815481fb14c429940e583ea2a2a071c4370586029c27685750489031e4868fda818717f40d140c1904220fc09d40b98a5e2a2a054ce130151020e0c780828027030404a80010656004c5a380af000206044cb4013812a0c9419583190002004c5aa80b9015e00045a1800101822d4c37b8001132e1b2c8b7871c817300045ac82af015e1eac00086cf16862d4c49885a9125e039450283690dee447c19991b70b862284344880b0e6a02e2024c3671409004e04a832b064a004c11f80e48027004c0609217009202540c784608093001c35284608027001c6d580c100c216cc0098095000e08fc12688ff028601243bd80c3227e2ad44f740c380c216cc04a83250656165435e865d012a0004063918b09262b0a024c0c1012a0934009832b000e000409b846d04dd004e04a8007083201243bb85b106ea3c6c101824d002501260038095009209c478d4049812a0304024818f04f2485c23040498ef20d7c3b691270182025419580070d4a0124064890d162a030c75289ee8187000409a85b709d614044b28ee08183001c04a887901fa065c06083cb009600043848094818302540cb80fd000e3a4c125823f01c621e400080c301020674060826e833b001c04a88791d2608fc07e8197018602043eb41978f8e115402540fda4be0252079c18f1c49012e90780590096038607e91c680b344e499e83b8809729749078ba30452008407991170f7604e4227805901c2065c2c090491fce38fc085804b06560ee40cdc9332275012e52e919118f208e415089150b120984025868081c301649078229027244b43dd8a5d174604b4070919118f20a8448a826111ee2c4a070c0210772025c3bc894e80b3483c52e8ba303362bcc114920f027244b408b80e1089e29741e28c830b1216443b682390e5601620cdd20f14ba2e8c4f88197812a001c19588830771060e47d88fd11d2235418687950d2105b61708b4c81fb017419580210361027604e8c2a80f72a2c4d38a7080c7384c59b404383da05b42bd40098012391c02188968013018c0c18fad121a018c01c80092002104c8d190d12011002603180092162403a031c009201e08448008009201e)) (q (ReplayFast.packedGroup 6 0x1de44a784910a5502de004802114ba1d5489386a50ce619c4541812680d3002403440218012008409a89a50d4a084c3be8675016e0db407490c1096e0472074cb6d001204d41d4918f0d4a11fc4d2877d0eaa118c3ab881f01d212344248915021d047647b8130821f00243428fbb1fba3f247ba86250f9d03a605b8009026a1d54893802105c6073205bc009026a1d548a7819080e701cc2268c2900e61f1c18c842f000601e409680b7144e059c4e58bd7043a3bcc3ee87d90fda21c48e4866f2626323a05bca25000626dc03987c7064e0c64217844d00f204b417b80e9043a043c496892b015e2bbc08f806500d602dc3ec88710cde257c1f78124816f01e4001811d016e25a2092c36b1042222c06e85bf048e31fc929880f017e04943e0411f843a041c3ee87d90fda208443891c90329043e10e8073089a10bc07487c7064e0c6403c8003010e04b403681070fba1f643f68821021e098411f8af901ba47246c18bdc821f0024108815f1c7e38d421084131c16437c71b4073821e01e4039410f823e01e4001810f00f2021c03c812d001204fc0d5918e827f44e47ee8ead054631d47ba410f821e2dda08fc11f044a404a08fc13f064e01e40968003010e047c718413f985e01e409f8aa9000625f4110812d09a2051c4f3413f944a02bc09f821b00f204b4001811f028f447c45387df037d04fe00189b6821f04b4001899d14122dec4b487b1021d04ee05a8a9e823b04b4074810480f304ec0108079023a117409f411d80f200748fb850b225a0d4c0c780090d4a19d48c78021025a26dc6138a89016a03a41bd8185182d01e600e91f7225a063c00486a50cea463c08e909b058a15140ec847f168e2a6403c413f825a054a00ec021031e002400e413b831e002401086a5003a449c0048021025a11f40a785fb0192027473a4139829e02747854121801249c208ec18f0012008492e822d0039045e0018464820300040c640f78012453a015c94b0055033e0048021010e063c3e3801c81833b44090409f8012197a016c0b5186500ae7518fa900560302004c0f70892033c04f9127004200cc01686550cae1c840d98009022e1c3449d8811020200040e64117806603dc067867503160dc2067c03301ee19d406781171826111208bc62b0d5903de6388b6d0066047435180cf07d103a606a80d717b1039e0c7828281bf00cc8d840cf80660dc43518033019e471c06f828323860f6c07340df87be4a547fd85c8819f471c34f80cf0316070a067c0330d463b2c385870f0e0e134c3c2815b0d5a18b4067828318260602067c70b02b61ab431680330d461c3c1ef82c108ad03067d58faf14ca3ea204fc033028e472a04dc0330f8d022e019893a80bb00042c78e1280b3027c19d4043a352228c87288a50fda01bc021805902ee03dc07440598d4e07bc0db404b90ea143a00bc3cb01c62bca001d1a300b212ec00191a3267206d2001c2290976045c06f82cf222e232c00b87bb0006052c0d48b6d00963b6c20584090116026c02e8ab704b613cc28c409b9f6a3b4489187790df5017611484bb022e037c00b82cf222e232c20487bb000606a45b6805d12720cb404d813b21b1012e11481970976012c09c40979cb24ad472a4017802e448a025c14b0591005e8d18353045212ec0258117019e0b3c88b88cb0f76005c0018197121a289c04b80af163e2b840e28af1223e0d7c1b188a1161a03045454097845212ec02582cf222e232c3dd80030042025c0cd805c809706b4025844b004204fc0a841c5944e24340108b05163e25644628b1a835b448c513890d075612ec51b4151944e24340cb8021186e30fc62085611189005e0a5826104ba08a45b68197097644e409c87bb0ad5000e25d8b6d24be468c025814b0452404c1f4909d04c22bf48d180030e4608a425d8017022e0ffc5b681a91db5005e99e8003a346497c0a58229202612ec5b6804b07d24274130919108961ca47b886ff1eaa000c006801702a213dc57f41a98066468a0d2c87b144d066647c8efc832b19bc2df80dc814b13b405384090fde393408c8015003202920c9c48920cd05d6244907c80eb01bc03a417181aa0b4c8024165801248e40d887190325051e0d987208277096c7368eda80fb01f42324137a0ea130c0224123940e2b62089ca5d06e104063e38709063902862798e4900321022040c97902f5018655781aa808b011462c80a1151e01844de80a1029e28ac3b38aff2242316c0b8806d010238cc0d481ac80c32d3462d80a1137a0d4c030835f02020eb462f4101958e29c42dd912480c32a3c60e8c5b0f660d4c0c28060814308940809099145601140508c5b02260d4c1ae83630246317c2938c38824701b43d991a71146237c09187871871048e5cf8b690e8230e2089c22502460d4c1b1925d18b62b8c59481132249048e74f832b15fd0286022858f164e05948d8407386321c82022c04518be04dc62d87ab0142011461c865f024601cc09d84470fd22e345cb84f10ebe21942ee86c911b21cc451e832b012904ee1168a2b16ea01bc92e80871cd101ce61c8a2b043a08b400080b70766497409d808700e638fa09dc447188d04de050822d0203163c8098163131902860228a2b18b60284421821d18be1eac0808137153e111c55c8c390cd6035c16c8a70826f) (ReplayFast.packedGroup 6 0x2260c7800920f901d6342807480d72db415480810012063c0c9819f010601aa03bc18f00121f42035c077031e0fa403581b72541020e067818f024246c4040800907c6288c0e28fe71f7e12242108fe11d610206486818f1fb501fe7bc88bf1f9901f61f4807595e60082036c18f1dc603240d69098804b239438b89f08037396c2ec83f5073a186421b872521b203e438782490036114c06689d10a25006e21b88bf00d61c9486c83dd230a051436280f90e1e026c1e581250d0a009404189d10a26006c097894f09ea06e44928927187101ae21b872521b20f748c2814513a239b202ec41b05d90166486814f098901564a78c38808b05dc99a84ce8083179c3d7804111b623bc527869880831f843f9816103e6285a01ec095005f063c0df402d80f622e2008c01101161dfc089899080231b7c11e8055005a01143708011008200f401c80590eee00bc3818723258a05cc12d8a26805f016401e8041005a01140558007005d016601c803d008200b4893808b04b6039202ac6d90dbe01543478a41022a45ea02ac0591e82015202cc6e10186448202ac02d008a1b643708ecb00aa025493e83bb22be00ba02ac05500b2449c370814f00fe00b402281e9005e0004045805d03322d5202cc02d00b1015636c86df039100b636c86df010200b4035805507ce3d048bd402d80aa1dac3ba87790dc200b417484cb011100b603586310dbe00b43ba87790dc2449c0a78f0b021a384a035c06b0ed61de45b9912f024901ae3b58b730dbe050c380870300aa00b43ba87790dc2449c223854d080601ac7db81ff06e501ae07884470a9a02e4064840302f10156016876b0ef21b8489389f7024e2d9c0a1817b0e0604e40e58a7500aa0baa016c6d90dbe073434791290cf219942858045224e1c4c03589e502be065c5188a1b1452086406a802d145e1ecc9988171108a2d5c4148d5f0b3a11aa016c15f0a72289c516802d1026271a035c6d90dbe073434791290cf21de4285912700d604c454a8a7b151a0874169806d152614e45458a9110e60fb454380cb12e606a403782851512071c099406da24e04c44ad8a7080d7449c370814f0db21b7c0e6868f0cf201140a0806b024a051c29c813f127a125408e406b842e01140a086d90dbe073434791290cf2142c0358539039e035403682d300ea312c61b8187016a474c06d40758dbe1b640e68679225201140a08539039e1a3c03682d301aa0dac10b87a10ed61de428591270d9201d461e807d00f6041203ec187042e05043ee87d9111a2224438888f017e129441c813d02ae119c1d084e3187501d61698155005a1f643ed882121ca44ac06d828502fe06141a78c1e80db313c620815518d101ae10b804502821b6436f81cd0d1e142c0358c6f0ada228c45390e50fbe06745aa406b8dbe1b640e68679042e01140a091270dc2053c89487790a1601ac1958f09000e01d46268bc716a60d540598c211b6a01b43ec4075842e05042b687b3037a22b403e816f0166069c0c68b2e80db2084438888b111e44ac41c828507424b3c1a4813318ce492c09e8c6080d71b7c36c8679008a44a433287790a161b24389809503a2085c0a0856d0f66254c0de88a100fa129c03a806b00da208405a8aed0382238a0e8c095178e1be4581871b1a5a303c3ec832710420dcc4718201047e427a0e7cbc5177e05545de41cd8ef21dac5b9837083970f2c1828a7481031a3c04081c8808b1b8400680448107020c46341c980121ee2016c2190059071e194828c825f002409741c5801238920e1c009212d03ce00480f2837f00243aa41a580122692049c21b012505f62dc8382806b00a401a416980a2180a06fca6700a1026e0be80508117026c028cb6d013e00cc49d809f011600240df81a5068a0142045d1c700a206fc01983f10dc2027a03ec90b03de07f2028c07d00022d345b6807d012a06fc019808b07e205a406f803d00a105a60df800902d1037e14780508117022c04f407d801201f45b680df10664ce401740df81be4a2c0d58eac837f002408b41b78012463a0dac6db0c4506361b580d5017903be0da81ad0a8e150c4878539062e1dfc27387451fd603bc8eb890f211e41d461c8c2b145606340378e52836b1de489641b396a6211459741ad835a03240ec8033012a0cac07991f7002506b60428d9b01921fc401980c903b2366c0e9802f224e0e9202cd1f7022d000e001805880fb000c03e41238006048a09bc003026d004e0018012808b000c022407b800601ea0b4c00302d103ae00180ea8357000c16640c5800603120d4c00309bd069600185728337000c9b2419780060b9a0b3c00302cd06560018ff28323000c52c40c9800603220c6c0031379062e00189c88303000c4d9415f800625aa0adc003132d054e001899482a3000c4d0414b800627320a3c003137504fe00189b88263000c4bd41278006117a092c00308c1047e001899e823b000c4e0410f8f6614948bf8a7e81ff069461c40ef89764a6a074c0090d49021e25d8847010d02de25d8ac90f8e12ec56480cf08c9023600486c2804301e4618400d816e00841b880ef06ee0804004813516da4c5463c808d1d2a463c9388077001a0cda05bc0b70012008452e8755231e118c89386a50ce619c4541814f16da16e43dc823d0d72003c07f829f05f2))) (q (q (ReplayFast.packedGroup 6 0x47dc2238095006608b40018013014a2382009c537009d000e195800f23ee111c193822d0012004c05284f309f2029c29b800316e6016c6aa802480270cac04a803311c1003e5b6800f0066025489681ad1079003e007822d02ce004c40a802108ee015c545819115fa007409f8c0504822ef2009c033012a3f7400980ff00b1003e1169012801347dc2ba82730f8e29744f6800f1cee27b40078547003e02748fb805301161f1c07780210a7215d40358019087616f48fb89ed0a8e0024071907503562c9200fd1f70116003c3e380ef004214e42ba89ed0a8e04ac00f83a30012038c00c843b1e624c7c2de8f59025a0174756401f93da39da007c7c723ee27b4036800f1872243489687791229003e036854713da003c04580690192022c02f83a2801f01b422391f70a7215d40d6806b0032007c05384091c9a003c08c803b021101b64f684ca807700ec05b406b81163b6a034d1f7001200641ab801e80bf0134709405d8276052a01ec04d169100ee98a809b00ba483c557882d16da24340d88165007600f202ed20f155e227a02ad06d225e05a2026c04d013e00047ee804d0055014e2a180fe809b449c03d8001224e03247564013a24e004a020c0410f8e00cc7ee8047a24e00aa020d12700022d62001c003026d00f600180e08073000c5aa402f80061602015c0030ac1009e001819a804b000c1c8402380060652010c003024d00760018c4080131de498a800906e10066001843900321fba004c00314ba002408b81251c0a0ad2004c7790a8615d43fe8008803314e40924017835a44b200ac041144d004e00183270656058c4ac400d8006004a004c4190182004452a4003802e000c899800900060254006808510921a1409a80151fb63eec71c80271e8d005609a8003001202540068085109227c400a83e9036e186200ac003161e01cc130857f01d1003e00a8019014605ac08c400d801a000c0048a5d047208dc2c5800f212e102a00dc0d3020d005e0019120801b1c84001c00d2362000c0d69099001b0324001c003031e06da001cb6d003a006c0178003004a008c161800d0012005c0dd840b011a162c7da881105c6245441e8c38802f063c00e801b005e000c01288bf00460b0c0068009001e005411e85890b1616e41c2840705c6008436090d9122a005c02a4025831e112421b80748043006400783cb001a000c00d802f001208f42c685b905e20b8c01e86c10342248c0768c39169a08ac029810105f2192c3a64003803600bc00e818f02420024342884913e2008400186c9253e0b8c61c891516d6343a001c02b001a008c00e801b0d0a063c03e802f13e2008401c844900122124001825d128e0b8c25584b90a32009201cc18f034a023415c8f0f00d219c497e86b902f900ae0068685003a063c01789f1004201f400488490036008c0d2800306560c94950803900560b8c2dc93391c3500e67de8e3b004e3d22015c0fd238a0bba00dc01d0d0a063c00d8b6d00f9006e0c781210e5e00ac224801b003a039c11f802f034a00241d083db2542017c28c814510921b1401c882d0b72116201cccbb17de0a5c06e402b803a00bc0c78079174627c200dc01d01ce063c00d814d00f1006e22483cb003a039c0c78121034a00348d8837701d2082c31982010376005400c88bd1d22451c17b801b007200f42478b6d031e03dc017801d000609740048685021600ac40f80470af2230446188530f8a0e4c191861b012d011e28a87191c8206bc7e3403d889222fc1e5802f003a008c00486850996155407e84f4807306d40dc401d80720f8c00e4039800609740048685003a0f2c1ef802f1f8a17047dd883d041d0076011801c8057063c12e80090d0a250c01540259e8e3eec40f8f048047063c229807901d219cc226803d004a114c5d14017889213cc05082e30a95000e00180ad00da01aa001c06b04f6000c224801700ee22fc1428b6d007224341e5806b031e0974004868508a63f9c6cc8eb11c7a3efc7e682710b06008c1bc85a50122187c7a5884b109e08bc72780472176442c3da80f501f61cdc02e83fd0c9a05640c480d9017a2094456895d0aae06dc5f5401796da00e448680170342000c22483cb00d6063c13d80090d0a3f9c7588e3d1f7e008c2d28733025201fa01cc18f1dc6000c224818f001200e445f81748073000c035818f04ba1a14044842100720f7c1ed8e5501023e4201cc18f0112108401c804c810309c47df82df1eb5013625690328073063c0448421000601ac5b6825d1f220fa4310808f04ee3d6c0268fbe802f000c1e5806b031e002400b890d151600e412e8fe71d6209ec1388b6d016638f47a58a1f1f7d00e600b8a8b0072243400183cb031e0024342811f1fce3ac47e6861f0162088c5b68fbe8073000c2298449031e0fac45f807716fe2e1401c895f036e2cd201cc87111423ff40068b8a802f005c0c7800902e9005e0c781b70006112445f807714e20fac2298017016a03ac0a98151001a1e8c5ac4017831e06fc7584003831e031c0c7868500420204001808909120e7401788f48007063c0408685004211bc0c7808101121a14010806b001212240018017033d000e0d68003007203145794081831e02040e182c28103063c7ed808701e501ae342806b0106039c040818f011212245b68e5b00f9) (ReplayFast.packedGroup 5 0x46f2006c04d0026003c0ad8a05000e02bc0888ad9003e05c42d489e3165d001e026800d16b200ac003400d809a0034538800f02b6004c00f91a71146439400b8b4d00a2068c0088b5106a601ec2c24007809a003c0ad8013003e469c45388d50f66489c597800d14e2281445188df114a20dc110805120ca2d1400c876724ba0cac4f1835304063f745a18e010eca001c1b4815d16a21b243e583f105fe010c5a34019809a00345388a05001e056c009801f234e229c46a87df114a22343f68221125e24c43d9809515b2048c34b86950096006469681030f2a19a433385dd0bc61b240f980d1016228e40228b4e801b0134502800f02b6004c00f91a7114e235411087b303420894006801d16b24974091802b0d2a012c2ee86c90be628e418d8967169d007e00f804d001e449c010400d809a025400680270b1e009200fc04d003e003a012c9e30e1100865ac85271691007e2f08a70802f01340128ad9001e056c0098017015e04445024017803e009400b804d14e2003c00987b31d3e308c502812306323e345a1401f809a003c010801302b6469c45188df002e29c43d98353224e0d745ac8b450e761d043b1863d009a009456c8095001e0084009815b234e229c3ef88a50fda088400f8017140a048c6968103006207cc0a4802902ed0096026801f165e005c538800f0b1e449c4f180af16b201245a14021801e148400b848f1516449c26c401f802e013400f912714e1007e00f848f09b1007e00b800f00261ecc02692cd114e2354538815b008e489a00ec01106c629c200bc01d002e02bc0d08013009a003c008835300f6043c502401d80360684247800f0436004c2928571114621b40268555003e00745ac401f829e243407f8efe803b014405a86430852109c1c483eb006d006e026815a8033019c00d4017802e003c38985250342006418c8013009a0ddc0ad807b168625044c481b2803301345a48017001e086c00985250ae2229447481a1009a006403d8ad9019217a400e80951d4500760d080c9003a0034758401d8bba0c343ca800d0a5100660d0848f009a006419280628033004c0078a21030202d401f4017801e1c4c00985250342123c028801700321bac2aa801d0e321284843401d8032003c10d8f6d188a062c05a809314690066007821b002614942b888a511d2007428386c90342123c0b4835305f6006200ec31f0033013450240178026003c10d85250ae2229447486f705ee068424787b3009a01445d9864106321b2436882a700aa0ea41a9802d1689004e0268038801f01345a940018012000c24780010151000e1168377007a005c5b6832b001e)) (q (ReplayFast.packedGroup 4 0x348fb8537088e000c05780070f52006c321800f18960d6c5a5400f8036002405a80070432000400291f70a6e0ecc8968353126900260008005001a47dc29b8815088e002406f8003015e001c3d4801b15162a3454886430cd61d7c39c82ad09e221dc38a8df3017500060008b4d000200140068447188e19ac00d80d71872000c05780070f520b6410e8a2a801b00040028003015e006c0068c2b001e28ac1498bf11782278c604400f800a000c0578001001a30ac2f3801b000230ac57f8071000a000c0308023013100360029219001e2434006400f800e190c0028003015e1ea4026912d0f8e2d1c5a883530632179c28d81832451003600280090116001c00180af00361f1c7ee83190c8600540174007800a00240268b588003001400080030012123c375804d0f8e00cc0b6802b1fd1000600287c70066000c004848f0dd60004539802b2101000600280030012123c375804100010016009804d001e056c00f91a7114221c45028007015e0014088800d00de00445a192e7047e005c1579349242e20e45a5401780260134502801f001e001c057801116860c7c4a2815d02b6003403291a7115a08844978931002e2cbc0d98035031900460268013001e056c5028007015e044456c826f003e469c450882113c60c944a68b2f004e) (q (ReplayFast.packedGroup 1 0x2bf408d8a2680030014006800f0036001c004800123ee14dc61e81870e72111c61b866b01ae086400180af0f52289c3e3800b0a79003e0048001000a) (ReplayFast.packedGroup 0 0x13000a000c057801b001a111c0078c370002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31361 : (runProg 6 (evenMask 217) (s31361,get4 s31361 0) p31361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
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
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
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
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h44 h76 h82 h86 h88 h90 h96 h102 h104 h108 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31361 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R (R Z7647 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u79 Z743 79),(R Z4936 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1897,(R (R Z5509 u26 26) u90 90),Z1897,Z1897⟩,⟨Z2685,Z6700,Z2685,Z2685⟩⟩,⟨⟨Z186,Z3703,(R (R Z7848 u44 44) u108 108),Z186⟩,⟨Z1016,Z5095,Z1016,Z1016⟩,⟨Z2125,(R Z5621 u102 102),Z2125,Z2125⟩,⟨(R u127 Z2852 127),Z6898,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3879,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1369,(R (R Z5229 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2342,Z5852,Z2342,Z2342⟩,⟨(R u127 Z3049 127),(R Z7092 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4764,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5383 u86 86) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2518 49),Z6348,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3226 u128 128),(R (R Z7429 u44 44) u108 108),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3536,(R (R Z7700 u44 44) u108 108),Z35⟩,⟨(R u15 Z767 15),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1943,(R (R Z5528 u26 26) u90 90),Z1943,Z1943⟩,⟨(R u49 Z2707 49),(R (R Z6774 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3758,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1085,Z5151,Z1085,Z1085⟩,⟨Z2155,Z5770,Z2155,Z2155⟩,⟨(R u104 Z2891 104),(R Z6946 u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u1 Z415 1),Z4132,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1414,(R Z5282 u102 102),Z1414,Z1414⟩,⟨Z2359,Z6000,Z2359,Z2359⟩,⟨Z3099,(R (R Z7147 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨Z671,(R Z4791 u86 86),Z671,Z671⟩,⟨Z1765,(R Z5404 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2544 49),Z6419,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3257 127),(R Z7491 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3591,Z7756,(R u82 (R u65 Z71 65) 82)⟩,⟨Z922,(R Z5014 u76 76),Z922,Z922⟩,⟨(R u104 Z2013 104),(R (R (R Z5556 u26 26) u90 90) u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2765,(R Z6805 u88 88),Z2765,Z2765⟩⟩,⟨⟨Z284,Z3799,Z284,Z284⟩,⟨(R (R Z1176 u88 88) u95 95),Z5174,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2185 u108 108),(R Z5798 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2955 113),Z6981,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z472,(R (R Z4372 u26 26) u90 90),Z472,Z472⟩,⟨Z1479,(R Z5326 u86 86),Z1479,Z1479⟩,⟨Z2384,(R (R Z6083 u44 44) u108 108),Z2384,Z2384⟩,⟨(R u63 Z3140 63),(R Z7308 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z704,(R (R Z4821 u26 26) u90 90),Z704,Z704⟩,⟨Z1812,(R (R Z5424 u26 26) u90 90),Z1812,Z1812⟩,⟨(R u49 Z2597 49),(R (R Z6552 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,(R Z7529 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z139,Z3651,(R (R Z7810 u44 44) u108 108),Z139⟩,⟨Z977,(R Z5052 u76 76),Z977,Z977⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5573 u26 26) u90 90),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6861,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3848,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1207 u32 32),(R (R Z5199 u86 86) u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2240 u108 108),Z5819,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3003,(R (R Z7027 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4420 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1536,(R Z5345 u86 86),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6151 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3200,Z7375,Z3200,Z3200⟩⟩,⟨⟨Z721,Z4894,Z721,Z721⟩,⟨(R u104 Z1856 104),Z5469,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2658,(R (R Z6655 u44 44) u108 108),Z2658,Z2658⟩,⟨Z3399,(R Z7561 u88 88),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R (R Z7662 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R (R Z4942 u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1919 u102 102),(R (R Z5514 u26 26) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2691,Z6716,Z2691,Z2691⟩⟩,⟨⟨(R Z193 u76 76),Z3710,Z7852,(R Z193 u76 76)⟩,⟨Z1046,(R (R Z5105 u26 26) u90 90),Z1046,Z1046⟩,⟨Z2133,(R Z5676 u102 102),Z2133,Z2133⟩,⟨Z2866,Z6921,Z2866,Z2866⟩⟩,⟨⟨(R Z379 u40 40),Z3883,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1376,(R (R Z5234 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2347,Z5863,Z2347,Z2347⟩,⟨(R u127 Z3057 127),(R (R Z7113 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4774,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1712,(R (R Z5388 u86 86) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2525 113),(R Z6371 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3233 63),(R (R Z7439 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R (R Z7724 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1950 u40 40),(R (R Z5543 u26 26) u90 90),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2731 113),Z6782,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3762,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1092,Z5155,Z1092,Z1092⟩,⟨Z2167,Z5779,Z2167,Z2167⟩,⟨(R u49 Z2914 49),(R Z6950 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4200 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1429,Z5297,Z1429,Z1429⟩,⟨Z2363,(R (R Z6012 u44 44) u108 108),Z2363,Z2363⟩,⟨(R (R Z3118 u108 108) u128 128),Z7162,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z688,(R Z4796 u86 86),Z688,Z688⟩,⟨Z1782,(R Z5410 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2568 113),(R (R Z6475 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3265 63),(R Z7502 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R (R Z7761 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z948,(R (R Z5023 u76 76) u102 102),Z948,Z948⟩,⟨(R u104 Z2062 104),(R (R Z5560 u26 26) u90 90),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2771,Z6826,Z2771,Z2771⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3813,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1183,Z5178,Z1183,Z1183⟩,⟨Z2189,(R Z5803 u102 102),Z2189,Z2189⟩,⟨Z2965,Z6989,Z2965,Z2965⟩⟩,⟨⟨Z503,(R (R Z4392 u26 26) u90 90),Z503,Z503⟩,⟨(R Z1494 u95 95),(R (R (R (R Z5331 u26 26) u86 86) u90 90) u102 102),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2393,Z6095,Z2393,Z2393⟩,⟨(R u127 Z3154 127),(R Z7316 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z708,(R (R Z4825 u26 26) u90 90),Z708,Z708⟩,⟨Z1817,(R (R Z5428 u26 26) u90 90),Z1817,Z1817⟩,⟨(R u113 Z2621 113),Z6564,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3351,(R (R (R Z7541 u44 44) u88 88) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z150,Z3665,Z7817,Z150⟩,⟨Z990,Z5058,Z990,Z990⟩,⟨Z2084,(R (R Z5578 u26 26) u90 90),Z2084,Z2084⟩,⟨(R u63 Z2811 63),(R (R Z6876 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3860,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1260 u26 26),(R Z5206 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2305,Z5828,Z2305,Z2305⟩,⟨(R Z3013 u90 90),Z7031,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4735 u76 76) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5356 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2454,Z6163,Z2454,Z2454⟩,⟨Z3208,(R (R Z7391 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4912 u76 76) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1868 u108 108),(R Z5473 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2665,Z6672,Z2665,Z2665⟩,⟨Z3432,(R Z7566 u88 88),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3510,(R (R Z7680 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),(R (R Z4946 u76 76) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1929,(R (R Z5518 u26 26) u90 90),Z1929,Z1929⟩,⟨Z2695,(R (R Z6726 u44 44) u108 108),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z201 1),Z3735,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5110 u26 26) u90 90),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2141,(R Z5756 u102 102),Z2141,Z2141⟩,⟨(R Z2880 u40 40),(R Z6932 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u104 Z392 104),Z3984,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1389 u95 95),Z5269,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2351,(R (R Z5934 u44 44) u108 108),Z2351,Z2351⟩,⟨Z3068,Z7129,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z647 79),Z4781,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1735,(R Z5392 u86 86),Z1735,Z1735⟩,⟨(R u113 Z2530 113),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3238 63),Z7450,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,(R (R Z7736 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1998 u40 40),(R (R Z5548 u26 26) u90 90),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2739 113),(R Z6794 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z258,Z3767,Z258,Z258⟩,⟨Z1130,(R Z5160 u102 102),Z1130,Z1130⟩,⟨Z2171,(R Z5789 u102 102),Z2171,Z2171⟩,⟨(R u49 Z2930 49),(R Z6956 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4259 u26 26) u86 86) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1452,(R Z5314 u86 86),Z1452,Z1452⟩,⟨Z2367,Z6023,Z2367,Z2367⟩,⟨(R (R Z3123 u108 108) u128 128),(R (R Z7166 u44 44) u108 108),(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨Z692,Z4810,Z692,Z692⟩,⟨Z1787,(R Z5414 u86 86),Z1787,Z1787⟩,⟨(R u113 Z2572 113),(R (R Z6515 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3270 63),(R Z7510 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,Z7765,(R u65 Z116 65)⟩,⟨Z961,(R (R Z5028 u76 76) u102 102),Z961,Z961⟩,⟨(R u104 Z2066 104),(R (R Z5564 u26 26) u90 90),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2776,Z6837,Z2776,Z2776⟩⟩,⟨⟨(R u15 Z302 15),Z3827,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1189,Z5187,Z1189,Z1189⟩,⟨(R Z2214 u44 44),(R Z5809 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2977,Z6997,Z2977,Z2977⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4407 u26 26) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1499 u95 95),(R (R (R Z5335 u26 26) u86 86) u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2398 u102 102),(R Z6115 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3165 127),Z7340,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z713,(R Z4869 u102 102),Z713,Z713⟩,⟨Z1828,(R Z5434 u102 102),Z1828,Z1828⟩,⟨(R u113 Z2632 113),Z6588,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3372,(R Z7545 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z160,Z3680,Z7837,Z160⟩,⟨(R u82 Z998 82),(R (R (R Z5074 u26 26) u86 86) u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2104,(R (R Z5582 u26 26) u90 90),Z2104,Z2104⟩,⟨(R u127 Z2834 127),Z6883,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z349,Z3866,Z349,Z349⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5213 u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2319,Z5843,Z2319,Z2319⟩,⟨(R Z3017 u90 90),Z7036,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z576,(R Z4744 u76 76),Z576,Z576⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R Z5373 u86 86) u102 102),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R Z2478 u40 40),(R (R Z6275 u44 44) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3212,(R Z7400 u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z734 15),(R Z4920 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1881,(R Z5480 u102 102),Z1881,Z1881⟩,⟨Z2671,(R (R Z6680 u44 44) u108 108),Z2671,Z2671⟩,⟨Z3437,(R (R Z7600 u44 44) u108 108),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3521,Z7689,(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R (R Z4951 u76 76) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1933,(R (R (R Z5523 u26 26) u90 90) u102 102),Z1933,Z1933⟩,⟨Z2699,(R Z6734 u88 88),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z221 65),Z3742,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1078,(R (R Z5114 u26 26) u90 90),Z1078,Z1078⟩,⟨Z2145,Z5762,Z2145,Z2145⟩,⟨(R Z2884 u40 40),Z6938,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z406,(R (R Z3996 u26 26) u90 90),Z406,Z406⟩,⟨Z1394,Z5274,Z1394,Z1394⟩,⟨Z2355,(R Z5975 u88 88),Z2355,Z2355⟩,⟨Z3086,Z7134,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z658 79),(R Z4786 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1759 u102 102),(R Z5399 u86 86),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6389 u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3247 63),(R (R Z7480 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3578,Z7744,(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R Z4987 u76 76),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R u104 Z2006 104),(R (R (R Z5552 u26 26) u90 90) u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2750,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2750,Z2750⟩⟩,⟨⟨Z267,Z3774,Z267,Z267⟩,⟨Z1167,Z5165,Z1167,Z1167⟩,⟨Z2181,(R Z5793 u102 102),Z2181,Z2181⟩,⟨(R u113 Z2946 113),Z6972,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z455,(R Z4284 u86 86),Z455,Z455⟩,⟨Z1468,(R Z5321 u86 86),Z1468,Z1468⟩,⟨Z2377,Z6063,Z2377,Z2377⟩,⟨(R u63 Z3127 63),(R Z7293 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z696,(R (R (R Z4817 u26 26) u90 90) u102 102),Z696,Z696⟩,⟨Z1796,(R (R Z5419 u26 26) u90 90),Z1796,Z1796⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6536,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3319,(R Z7525 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R (R Z7788 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R Z967 u81 81),(R Z5044 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u104 Z2076 104),(R (R Z5568 u26 26) u90 90),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2800 u102 102),Z6847,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3831,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1198,(R (R (R Z5194 u26 26) u86 86) u90 90),Z1198,Z1198⟩,⟨Z2235,(R Z5813 u102 102),Z2235,Z2235⟩,⟨Z2992,(R (R Z7004 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4412 u26 26) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1510,(R (R (R Z5339 u26 26) u86 86) u90 90),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6132,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3182,(R (R Z7357 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z717,Z4877,Z717,Z717⟩,⟨(R (R Z1843 u40 40) u44 44),Z5465,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2636 113),Z6615,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3392,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z173,Z3686,(R (R Z7844 u44 44) u108 108),Z173⟩,⟨Z1005,(R Z5086 u86 86),Z1005,Z1005⟩,⟨Z2110,(R (R Z5586 u26 26) u90 90),Z2110,Z2110⟩,⟨(R u127 Z2846 127),Z6891,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z359,Z3875,Z359,Z359⟩,⟨Z1343,(R (R Z5223 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2329,Z5848,Z2329,Z2329⟩,⟨(R u63 Z3031 63),(R (R Z7077 u44 44) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4753,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5379 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2509 49),Z6319,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3222,(R Z7408 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z738 15),(R Z4927 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1892,Z5492,Z1892,Z1892⟩,⟨Z2679,(R (R Z6687 u44 44) u108 108),Z2679,Z2679⟩,⟨Z3454,(R (R Z7624 u44 44) u108 108),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,Z7650,(R u1 Z4 1)⟩,⟨(R u79 Z744 79),(R (R Z4937 u76 76) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,(R (R Z5511 u26 26) u90 90),Z1911,Z1911⟩,⟨Z2686,Z6703,Z2686,Z2686⟩⟩,⟨⟨(R Z189 u76 76),Z3704,Z7849,(R Z189 u76 76)⟩,⟨(R Z1021 u88 88),Z5099,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2128,(R Z5622 u102 102),Z2128,Z2128⟩,⟨Z2855,Z6899,Z2855,Z2855⟩⟩,⟨⟨(R Z376 u40 40),Z3880,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1370,(R (R Z5231 u26 26) u90 90),Z1370,Z1370⟩,⟨Z2343,Z5853,Z2343,Z2343⟩,⟨(R u127 Z3050 127),(R Z7093 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4768 u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5384 u86 86) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2521 49),(R Z6360 u88 88),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R Z3227 u128 128),Z7432,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3538,Z7703,(R u1 Z36 1)⟩,⟨(R u79 Z786 79),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1944,(R (R Z5529 u26 26) u90 90),Z1944,Z1944⟩,⟨(R u49 Z2717 49),Z6776,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3759,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1086,Z5152,Z1086,Z1086⟩,⟨Z2156,Z5772,Z2156,Z2156⟩,⟨(R u104 Z2897 104),(R Z6947 u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4133 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1419 u32 32),(R Z5284 u102 102),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2360,Z6007,Z2360,Z2360⟩,⟨Z3101,Z7150,Z3101,Z3101⟩⟩,⟨⟨Z676,(R Z4792 u86 86),Z676,Z676⟩,⟨Z1770,(R Z5406 u86 86),Z1770,Z1770⟩,⟨(R u49 Z2546 49),Z6428,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3258 127),(R Z7495 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z88,Z3595,Z7758,Z88⟩,⟨Z935,(R Z5017 u76 76),Z935,Z935⟩,⟨Z2015,(R (R (R Z5557 u26 26) u90 90) u102 102),Z2015,Z2015⟩,⟨Z2767,Z6812,Z2767,Z2767⟩⟩,⟨⟨(R Z294 u86 86),Z3800,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5175,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2186 u108 108),(R Z5799 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2956 113),Z6982,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4376 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1480,(R (R (R Z5327 u26 26) u86 86) u90 90),Z1480,Z1480⟩,⟨Z2386,(R (R Z6084 u44 44) u108 108),Z2386,Z2386⟩,⟨(R u127 Z3151 127),(R Z7310 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z705,(R (R Z4822 u26 26) u90 90),Z705,Z705⟩,⟨Z1813,(R (R Z5425 u26 26) u90 90),Z1813,Z1813⟩,⟨(R u49 Z2598 49),Z6555,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3327,(R Z7530 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3654,(R (R Z7811 u44 44) u108 108),Z141⟩,⟨Z979,(R Z5053 u76 76),Z979,Z979⟩,⟨(R u104 Z2081 104),(R (R Z5574 u26 26) u90 90),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6869 u44 44) u108 108),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3854,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1208 u32 32),(R Z5201 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2241,Z5820,Z2241,Z2241⟩,⟨Z3005,(R (R Z7028 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z551 79),(R Z4601 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 Z1542 96),(R Z5346 u86 86),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6152 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3201,(R (R Z7388 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z722,(R (R Z4905 u76 76) u86 86),Z722,Z722⟩,⟨(R u104 Z1857 104),Z5470,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2660,(R (R Z6656 u44 44) u108 108),Z2660,Z2660⟩,⟨Z3412,(R Z7562 u88 88),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R (R Z7673 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z750 79),(R (R (R Z4943 u76 76) u86 86) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1920 u102 102),(R (R Z5515 u26 26) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2692,(R Z6717 u88 88),Z2692,Z2692⟩⟩,⟨⟨Z194,Z3716,Z194,Z194⟩,⟨Z1048,(R (R (R Z5106 u26 26) u90 90) u102 102),Z1048,Z1048⟩,⟨Z2134,Z5683,Z2134,Z2134⟩,⟨Z2872,(R (R Z6927 u44 44) u108 108),Z2872,Z2872⟩⟩,⟨⟨Z380,Z3884,Z380,Z380⟩,⟨Z1377,Z5244,Z1377,Z1377⟩,⟨Z2348,Z5864,Z2348,Z2348⟩,⟨(R u127 Z3061 127),(R (R Z7123 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4775 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1723,(R (R Z5389 u86 86) u102 102),Z1723,Z1723⟩,⟨(R u113 Z2526 113),(R Z6372 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3234 63),Z7441,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,Z7730,(R u1 Z42 1)⟩,⟨(R u79 Z793 79),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1977,(R (R Z5544 u26 26) u90 90),Z1977,Z1977⟩,⟨(R u113 Z2732 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z244,Z3763,Z244,Z244⟩,⟨Z1096,(R Z5157 u102 102),Z1096,Z1096⟩,⟨Z2168,Z5780,Z2168,Z2168⟩,⟨(R u49 Z2920 49),(R Z6951 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4213,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1438 96),Z5309,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2364,Z6015,Z2364,Z2364⟩,⟨(R Z3119 u128 128),(R (R Z7163 u44 44) u108 108),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z689,(R Z4797 u86 86),Z689,Z689⟩,⟨Z1783,(R Z5411 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2569 113),(R (R Z6476 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3266 63),(R Z7503 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R (R Z7762 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z949,(R (R Z5024 u76 76) u102 102),Z949,Z949⟩,⟨(R u104 Z2063 104),(R (R Z5561 u26 26) u90 90),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2773,Z6827,Z2773,Z2773⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3816,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1185,Z5179,Z1185,Z1185⟩,⟨Z2203,(R Z5804 u102 102),Z2203,Z2203⟩,⟨Z2966,Z6990,Z2966,Z2966⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4393 u26 26) u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1495 u95 95),(R (R (R Z5332 u26 26) u86 86) u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2395 u102 102),Z6096,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3162 127),(R Z7317 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z710,(R Z4859 u102 102),Z710,Z710⟩,⟨Z1818,(R (R Z5429 u26 26) u90 90),Z1818,Z1818⟩,⟨(R u113 Z2622 113),Z6568,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3352,(R Z7542 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z152,Z3670,(R (R Z7833 u44 44) u108 108),Z152⟩,⟨(R Z991 u18 18),(R (R Z5059 u26 26) u90 90),(R Z991 u18 18),(R Z991 u18 18)⟩,⟨Z2089,(R (R Z5579 u26 26) u90 90),Z2089,Z2089⟩,⟨(R u63 Z2814 63),(R (R Z6877 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3861,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,(R Z5207 u86 86),Z1274,Z1274⟩,⟨Z2313,Z5838,Z2313,Z2313⟩,⟨(R Z3014 u90 90),Z7032,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4737 u26 26) u76 76) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5359 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6164,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3209,Z7393,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z730 15),(R Z4917 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1871,(R Z5477 u102 102),Z1871,Z1871⟩,⟨Z2666,(R (R Z6675 u44 44) u108 108),Z2666,Z2666⟩,⟨Z3433,(R (R Z7573 u44 44) u108 108),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3515,(R (R Z7681 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4947 u76 76) u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1930,(R (R Z5519 u26 26) u90 90),Z1930,Z1930⟩,⟨Z2696,Z6728,Z2696,Z2696⟩⟩,⟨⟨(R u1 Z206 1),Z3737,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5111 u26 26) u90 90),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2142,(R Z5757 u102 102),Z2142,Z2142⟩,⟨Z2881,Z6934,Z2881,Z2881⟩⟩,⟨⟨(R u104 Z394 104),(R Z3988 u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1390 u95 95),Z5270,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2352,Z5959,Z2352,Z2352⟩,⟨Z3071,Z7131,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z648 79),Z4783,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1736,(R Z5393 u86 86),Z1736,Z1736⟩,⟨(R u113 Z2531 113),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3239 63),Z7451,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3561,Z7738,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2001 u40 40),(R (R Z5549 u26 26) u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2743 113),(R Z6795 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z261,Z3769,Z261,Z261⟩,⟨Z1153,(R Z5161 u102 102),Z1153,Z1153⟩,⟨Z2172,(R Z5790 u102 102),Z2172,Z2172⟩,⟨(R u49 Z2932 49),(R Z6957 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4260 u26 26) u86 86) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1464,(R Z5317 u86 86),Z1464,Z1464⟩,⟨Z2368,Z6024,Z2368,Z2368⟩,⟨Z3124,Z7168,Z3124,Z3124⟩⟩,⟨⟨Z693,(R (R Z4813 u26 26) u90 90),Z693,Z693⟩,⟨Z1788,(R Z5416 u86 86),Z1788,Z1788⟩,⟨(R u113 Z2573 113),Z6519,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z7517 u44 44) u88 88) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,Z7766,(R u65 Z117 65)⟩,⟨(R Z964 u81 81),(R Z5032 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u104 Z2073 104),(R (R Z5565 u26 26) u90 90),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2778,(R (R Z6843 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u15 Z305 15),Z3828,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1192,Z5188,Z1192,Z1192⟩,⟨Z2229,(R Z5810 u102 102),Z2229,Z2229⟩,⟨Z2986,Z6998,Z2986,Z2986⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4408 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1500,(R (R (R Z5336 u26 26) u86 86) u90 90),Z1500,Z1500⟩,⟨(R Z2399 u102 102),(R Z6116 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3166 127),Z7341,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z714,(R Z4870 u102 102),Z714,Z714⟩,⟨Z1834,Z5442,Z1834,Z1834⟩,⟨(R u113 Z2633 113),Z6608,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3375,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z161,Z3682,Z7839,Z161⟩,⟨(R u82 Z999 82),(R Z5078 u86 86),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2105,(R (R Z5583 u26 26) u90 90),Z2105,Z2105⟩,⟨(R u127 Z2837 127),Z6885,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z353,Z3868,Z353,Z353⟩,⟨(R (R Z1286 u81 81) u90 90),Z5219,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2326,Z5844,Z2326,Z2326⟩,⟨Z3018,(R (R Z7063 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z579,(R Z4748 u76 76),Z579,Z579⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5374 u86 86),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6276 u44 44) u108 108),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3213,(R Z7401 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4921 u76 76) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1885,Z5484,Z1885,Z1885⟩,⟨Z2672,(R (R Z6681 u44 44) u108 108),Z2672,Z2672⟩,⟨Z3439,(R (R Z7607 u44 44) u108 108),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3525,(R (R Z7692 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1934,(R (R Z5524 u26 26) u90 90),Z1934,Z1934⟩,⟨Z2700,(R (R Z6743 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z225 65),Z3745,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1079,Z5123,Z1079,Z1079⟩,⟨Z2146,Z5764,Z2146,Z2146⟩,⟨(R Z2885 u40 40),(R (R Z6941 u44 44) u108 108),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4060 u76 76) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1402,(R Z5277 u102 102),Z1402,Z1402⟩,⟨Z2356,Z5991,Z2356,Z2356⟩,⟨(R Z3092 u44 44),Z7135,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4787 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1760 u102 102),(R Z5400 u86 86),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2541,(R Z6396 u88 88),Z2541,Z2541⟩,⟨(R u127 Z3253 127),(R (R Z7481 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,Z7746,(R u65 Z68 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z4988 u76 76),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u104 Z2007 104),(R (R (R Z5553 u26 26) u90 90) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2753,(R Z6802 u88 88),Z2753,Z2753⟩⟩,⟨⟨Z270,Z3793,Z270,Z270⟩,⟨Z1168,Z5166,Z1168,Z1168⟩,⟨Z2182,(R Z5794 u102 102),Z2182,Z2182⟩,⟨(R u113 Z2947 113),(R (R Z6977 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z459,(R Z4300 u86 86),Z459,Z459⟩,⟨Z1470,(R Z5323 u86 86),Z1470,Z1470⟩,⟨Z2378,Z6064,Z2378,Z2378⟩,⟨(R u63 Z3128 63),Z7296,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z697,(R (R Z4818 u26 26) u90 90),Z697,Z697⟩,⟨Z1799,(R (R Z5421 u26 26) u90 90),Z1799,Z1799⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6540,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3320,(R (R (R Z7526 u44 44) u88 88) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3645,(R (R Z7789 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R Z969 u81 81),(R Z5047 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z5569 u26 26) u90 90),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R Z2801 u86 86),(R (R Z6851 u44 44) u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z318 15),Z3832,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1201,(R Z5195 u86 86),Z1201,Z1201⟩,⟨(R Z2236 u108 108),(R Z5814 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2994,(R (R Z7011 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4413 u26 26) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1520,(R Z5342 u86 86),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6136,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3194,Z7359,Z3194,Z3194⟩⟩,⟨⟨Z718,Z4879,Z718,Z718⟩,⟨(R u104 Z1845 104),Z5466,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2645,Z6623,Z2645,Z2645⟩,⟨Z3393,(R (R (R Z7558 u44 44) u88 88) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z174,Z3688,(R (R Z7845 u44 44) u108 108),Z174⟩,⟨(R u82 Z1010 82),(R (R Z5088 u26 26) u90 90),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2112,Z5613,Z2112,Z2112⟩,⟨(R u127 Z2847 127),Z6893,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z364,Z3876,Z364,Z364⟩,⟨Z1362,(R (R Z5225 u26 26) u90 90),Z1362,Z1362⟩,⟨Z2330,Z5849,Z2330,Z2330⟩,⟨(R u63 Z3036 63),(R Z7085 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4754 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5380 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2511 49),Z6328,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3223,(R Z7409 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4928 u76 76) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1893,Z5499,Z1893,Z1893⟩,⟨Z2680,(R (R Z6688 u44 44) u108 108),Z2680,Z2680⟩,⟨Z3455,(R (R Z7626 u44 44) u108 108),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3465,(R (R Z7655 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u79 Z746 79),(R (R (R (R Z4938 u26 26) u76 76) u86 86) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1912,(R (R (R Z5512 u26 26) u90 90) u102 102),Z1912,Z1912⟩,⟨Z2688,Z6711,Z2688,Z2688⟩⟩,⟨⟨Z190,Z3706,Z7850,Z190⟩,⟨Z1023,(R (R Z5102 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2130,Z5669,Z2130,Z2130⟩,⟨Z2859,Z6917,Z2859,Z2859⟩⟩,⟨⟨(R Z377 u40 40),Z3881,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1371,(R (R Z5232 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2344,Z5857,Z2344,Z2344⟩,⟨(R u127 Z3051 127),(R Z7094 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4769,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5386 u86 86) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2522 49),(R Z6363 u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R Z3229 u128 128),Z7434,(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,Z7710,(R u1 Z37 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R (R Z4969 u26 26) u76 76) u90 90),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1945 u40 40),(R (R Z5530 u26 26) u90 90),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2719 49),Z6777,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3760,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1090,Z5153,Z1090,Z1090⟩,⟨(R Z2159 u44 44),Z5774,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z6948 u88 88),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4135 u26 26) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1425 96),Z5289,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2361,Z6008,Z2361,Z2361⟩,⟨Z3106,(R (R Z7158 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨Z678,(R Z4794 u86 86),Z678,Z678⟩,⟨Z1771,(R Z5407 u86 86),Z1771,Z1771⟩,⟨(R u49 Z2547 49),(R (R Z6432 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,(R (R Z7759 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z940,(R Z5018 u76 76),Z940,Z940⟩,⟨Z2029,(R (R (R Z5558 u26 26) u90 90) u102 102),Z2029,Z2029⟩,⟨Z2768,(R (R Z6813 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R Z295 u102 102),Z3810,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5176,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2187,(R Z5801 u102 102),Z2187,Z2187⟩,⟨(R u113 Z2958 113),Z6984,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4381 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1481,(R (R (R Z5328 u26 26) u86 86) u90 90),Z1481,Z1481⟩,⟨Z2387,Z6087,Z2387,Z2387⟩,⟨(R u127 Z3152 127),(R Z7311 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z706,(R (R Z4823 u26 26) u90 90),Z706,Z706⟩,⟨Z1814,(R (R Z5426 u26 26) u90 90),Z1814,Z1814⟩,⟨(R u49 Z2608 49),Z6556,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3328,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z146,Z3658,Z7813,Z146⟩,⟨Z980,(R Z5056 u76 76),Z980,Z980⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z5575 u26 26) u90 90),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2806,(R (R Z6874 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z335 79),Z3858,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1235,(R Z5204 u86 86),Z1235,Z1235⟩,⟨Z2295,Z5823,Z2295,Z2295⟩,⟨Z3008,(R (R Z7029 u44 44) u108 108),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z555 79),(R Z4617 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5350 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6155,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3202,(R (R Z7389 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨Z723,(R (R (R Z4907 u26 26) u76 76) u90 90),Z723,Z723⟩,⟨Z1860,Z5471,Z1860,Z1860⟩,⟨Z2663,Z6660,Z2663,Z2663⟩,⟨Z3418,(R Z7563 u88 88),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R (R Z7678 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),(R (R Z4944 u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1922 u102 102),(R (R Z5516 u26 26) u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2693,Z6719,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z199 1),Z3719,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1064,(R (R Z5107 u26 26) u90 90),Z1064,Z1064⟩,⟨Z2135,(R Z5754 u102 102),Z2135,Z2135⟩,⟨Z2874,Z6930,Z2874,Z2874⟩⟩,⟨⟨(R u104 Z383 104),Z3885,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1382,(R Z5249 u102 102),Z1382,Z1382⟩,⟨Z2349,Z5867,Z2349,Z2349⟩,⟨(R u127 Z3062 127),Z7125,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4777,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1733,(R Z5390 u86 86),Z1733,Z1733⟩,⟨(R u113 Z2527 113),(R Z6379 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3235 63),Z7442,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3547,Z7731,(R u1 Z44 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1989,(R (R Z5546 u26 26) u90 90),Z1989,Z1989⟩,⟨(R u113 Z2733 113),Z6791,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z247,Z3764,Z247,Z247⟩,⟨Z1100,(R Z5158 u102 102),Z1100,Z1100⟩,⟨Z2169,Z5786,Z2169,Z2169⟩,⟨(R u49 Z2921 49),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4215,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5311,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2365,Z6016,Z2365,Z2365⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z7164 u44 44) u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z690,(R Z4798 u86 86),Z690,Z690⟩,⟨Z1784,(R Z5412 u86 86),Z1784,Z1784⟩,⟨(R u113 Z2570 113),Z6488,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,Z7763,(R u1 Z104 1)⟩,⟨Z950,(R (R Z5025 u76 76) u102 102),Z950,Z950⟩,⟨(R u104 Z2064 104),(R (R Z5562 u26 26) u90 90),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2774,(R (R Z6834 u44 44) u108 108),Z2774,Z2774⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3817,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1186,Z5183,Z1186,Z1186⟩,⟨Z2204,(R Z5807 u102 102),Z2204,Z2204⟩,⟨Z2971,Z6993,Z2971,Z2971⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4395 u26 26) u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1496 u95 95),(R (R (R Z5333 u26 26) u86 86) u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2396 u102 102),Z6100,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3163 127),(R Z7319 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z711,Z4861,Z711,Z711⟩,⟨Z1821,(R (R Z5430 u26 26) u90 90),Z1821,Z1821⟩,⟨(R u113 Z2623 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3357,(R Z7543 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z158,Z3672,(R (R Z7835 u44 44) u108 108),Z158⟩,⟨Z995,Z5063,Z995,Z995⟩,⟨Z2095,(R (R Z5580 u26 26) u90 90),Z2095,Z2095⟩,⟨(R u63 Z2815 63),Z6881,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3863,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5208 u26 26) u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2315,Z5839,Z2315,Z2315⟩,⟨(R Z3015 u90 90),Z7034,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z568,(R Z4741 u76 76),Z568,Z568⟩,⟨(R u96 Z1644 96),(R Z5360 u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6168,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3210,Z7396,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z731 15),(R Z4918 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1873,(R Z5478 u102 102),Z1873,Z1873⟩,⟨Z2667,(R (R Z6676 u44 44) u108 108),Z2667,Z2667⟩,⟨Z3434,Z7586,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,Z7685,(R u65 Z24 65)⟩,⟨Z758,(R (R Z4948 u76 76) u86 86),Z758,Z758⟩,⟨Z1931,(R (R Z5520 u26 26) u90 90),Z1931,Z1931⟩,⟨Z2697,Z6729,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z212 1),Z3739,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5112 u26 26) u90 90),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2143,(R Z5758 u102 102),Z2143,Z2143⟩,⟨(R Z2882 u40 40),Z6935,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z3993 u26 26) u90 90),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1392 u95 95),Z5272,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2353,Z5960,Z2353,Z2353⟩,⟨Z3073,(R (R Z7132 u44 44) u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z656 79),(R Z4784 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1737,(R Z5395 u86 86),Z1737,Z1737⟩,⟨(R u113 Z2534 113),(R Z6387 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3241 63),Z7458,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,Z7739,(R u65 Z65 65)⟩,⟨(R u82 Z906 82),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z2002 u40 40),(R (R Z5550 u26 26) u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2744 113),(R Z6796 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z262,Z3771,Z262,Z262⟩,⟨Z1154,(R Z5162 u102 102),Z1154,Z1154⟩,⟨Z2179,(R Z5791 u102 102),Z2179,Z2179⟩,⟨(R u113 Z2940 113),(R Z6958 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4264 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1465,(R (R Z5318 u86 86) u102 102),Z1465,Z1465⟩,⟨Z2369,Z6032,Z2369,Z2369⟩,⟨(R u63 Z3125 63),Z7169,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z694,(R (R Z4814 u26 26) u90 90),Z694,Z694⟩,⟨Z1789,(R Z5417 u86 86),Z1789,Z1789⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6525,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3317,(R Z7520 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,Z7767,(R u65 Z118 65)⟩,⟨(R Z965 u81 81),(R Z5033 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u104 Z2074 104),(R (R Z5566 u26 26) u90 90),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2781,Z6845,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z308 15),Z3829,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1194,Z5189,Z1194,Z1194⟩,⟨Z2230,(R Z5811 u102 102),Z2230,Z2230⟩,⟨(R Z2989 u26 26),Z6999,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4409 u26 26) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1508,(R (R (R Z5337 u26 26) u86 86) u90 90),Z1508,Z1508⟩,⟨(R Z2400 u102 102),Z6120,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3175,Z7350,Z3175,Z3175⟩⟩,⟨⟨Z715,(R Z4871 u102 102),Z715,Z715⟩,⟨(R (R Z1839 u40 40) u44 44),Z5444,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2634 113),(R (R Z6611 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3378,(R Z7553 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z164,Z3683,Z7841,Z164⟩,⟨(R u82 Z1000 82),(R Z5084 u86 86),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2107,(R (R Z5584 u26 26) u90 90),Z2107,Z2107⟩,⟨(R u127 Z2840 127),(R Z6887 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z354,Z3873,Z354,Z354⟩,⟨(R Z1287 u81 81),Z5220,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2327,Z5845,Z2327,Z2327⟩,⟨(R u63 Z3024 63),Z7066,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z586,Z4751,Z586,Z586⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R Z5375 u86 86),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨(R u104 Z2495 104),Z6280,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3220,(R (R (R Z7406 u44 44) u88 88) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z736 15),(R Z4922 u76 76),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1886,Z5489,Z1886,Z1886⟩,⟨Z2673,(R (R Z6683 u44 44) u108 108),Z2673,Z2673⟩,⟨Z3451,(R (R Z7618 u44 44) u108 108),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3530,Z7694,(R u65 Z32 65)⟩,⟨(R u15 Z763 15),(R Z4956 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1941,(R (R Z5525 u26 26) u90 90),Z1941,Z1941⟩,⟨(R u49 Z2705 49),Z6767,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3746,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1080,(R Z5148 u102 102),Z1080,Z1080⟩,⟨Z2153,Z5765,Z2153,Z2153⟩,⟨Z2886,Z6943,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z411 1),(R Z4108 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1403,(R Z5278 u102 102),Z1403,Z1403⟩,⟨Z2357,Z5992,Z2357,Z2357⟩,⟨(R Z3094 u44 44),Z7136,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4789 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1761 u102 102),(R Z5401 u86 86),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2542 49),(R Z6400 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3254 127),(R (R Z7482 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3587,(R (R Z7754 u44 44) u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z4990 u76 76),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u104 Z2009 104),(R (R (R Z5554 u26 26) u90 90) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2755,(R Z6803 u88 88),Z2755,Z2755⟩⟩,⟨⟨Z272,Z3794,Z272,Z272⟩,⟨Z1171,Z5168,Z1171,Z1171⟩,⟨(R Z2183 u108 108),(R Z5795 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2952 113),Z6979,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z460,(R Z4308 u86 86),Z460,Z460⟩,⟨Z1471,(R Z5324 u86 86),Z1471,Z1471⟩,⟨Z2380,Z6072,Z2380,Z2380⟩,⟨(R u63 Z3137 63),(R (R Z7302 u44 44) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z702,(R (R Z4819 u26 26) u90 90),Z702,Z702⟩,⟨Z1808,(R (R (R Z5422 u26 26) u90 90) u102 102),Z1808,Z1808⟩,⟨(R u49 Z2595 49),Z6548,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3322,(R Z7527 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3647,(R (R Z7808 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z970,(R Z5048 u76 76),Z970,Z970⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5570 u26 26) u90 90),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6858 u44 44) u108 108),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3842,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1203 u32 32),(R Z5196 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2237 u108 108),(R Z5815 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2997,Z7012,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4415 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 Z1529 96),(R (R Z5343 u86 86) u102 102),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6140,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3195,Z7360,Z3195,Z3195⟩⟩,⟨⟨Z719,Z4880,Z719,Z719⟩,⟨(R u104 Z1850 104),Z5467,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2647,Z6624,Z2647,Z2647⟩,⟨Z3394,(R (R (R Z7559 u44 44) u88 88) u108 108),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z179,Z3697,(R (R Z7846 u44 44) u108 108),Z179⟩,⟨(R u82 Z1011 82),Z5092,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2115,Z5615,Z2115,Z2115⟩,⟨(R u127 Z2849 127),(R (R Z6896 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z365,Z3877,Z365,Z365⟩,⟨Z1364,(R (R (R Z5226 u26 26) u90 90) u102 102),Z1364,Z1364⟩,⟨Z2338,Z5850,Z2338,Z2338⟩,⟨(R u63 Z3037 63),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4758,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5381 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),(R (R Z6331 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3224 u128 128),(R Z7410 u88 88),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4930 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1894,Z5502,Z1894,Z1894⟩,⟨Z2682,Z6695,Z2682,Z2682⟩,⟨Z3458,(R (R Z7638 u44 44) u108 108),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3467,Z7658,(R u1 Z7 1)⟩,⟨(R u79 Z747 79),(R (R Z4939 u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1918 u102 102),(R (R Z5513 u26 26) u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2690,Z6713,Z2690,Z2690⟩⟩,⟨⟨(R Z192 u76 76),Z3708,Z7851,(R Z192 u76 76)⟩,⟨Z1025,(R (R Z5103 u26 26) u90 90),Z1025,Z1025⟩,⟨Z2131,(R Z5672 u102 102),Z2131,Z2131⟩,⟨Z2860,Z6920,Z2860,Z2860⟩⟩,⟨⟨(R Z378 u40 40),Z3882,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1375,(R (R Z5233 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2345,Z5859,Z2345,Z2345⟩,⟨(R u127 Z3056 127),(R (R Z7102 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4770 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5387 u86 86) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6364 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3232 63),Z7436,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,(R (R Z7723 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u79 Z788 79),(R (R (R (R Z4970 u26 26) u76 76) u90 90) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1948 u40 40),(R (R (R Z5542 u26 26) u90 90) u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2727 113),(R Z6779 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3761,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1091,Z5154,Z1091,Z1091⟩,⟨(R Z2162 u44 44),Z5775,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2912,(R Z6949 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4136 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1427 96),Z5294,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2362,(R (R Z6011 u44 44) u108 108),Z2362,Z2362⟩,⟨Z3112,Z7159,Z3112,Z3112⟩⟩,⟨⟨Z679,(R Z4795 u86 86),Z679,Z679⟩,⟨Z1772,(R Z5408 u86 86),Z1772,Z1772⟩,⟨(R u49 Z2549 49),(R (R Z6473 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7499 u88 88),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R (R Z7760 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z941,(R Z5020 u76 76),Z941,Z941⟩,⟨(R u104 Z2061 104),(R (R Z5559 u26 26) u90 90),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2769,(R (R Z6824 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3811,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5177,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2188 u108 108),(R Z5802 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2961,(R (R Z6987 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z492,(R (R Z4383 u26 26) u90 90),Z492,Z492⟩,⟨Z1482,(R (R (R Z5330 u26 26) u86 86) u90 90),Z1482,Z1482⟩,⟨Z2390,Z6088,Z2390,Z2390⟩,⟨(R u127 Z3153 127),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z707,(R (R Z4824 u26 26) u90 90),Z707,Z707⟩,⟨Z1815,(R (R Z5427 u26 26) u90 90),Z1815,Z1815⟩,⟨(R u49 Z2610 49),Z6563,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3341,(R Z7538 u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z147,Z3661,Z7815,Z147⟩,⟨Z989,(R Z5057 u86 86),Z989,Z989⟩,⟨Z2083,(R (R Z5577 u26 26) u90 90),Z2083,Z2083⟩,⟨(R u63 Z2808 63),(R (R Z6875 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3859,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1259 u26 26),(R Z5205 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2300,Z5824,Z2300,Z2300⟩,⟨Z3012,(R (R Z7030 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z556 79),(R Z4620 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5353 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6156,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3203,(R (R Z7390 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z726 15),(R Z4911 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1863 104),Z5472,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2664,Z6668,Z2664,Z2664⟩,⟨Z3420,(R Z7564 u88 88),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R (R Z7679 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u79 Z753 79),(R (R Z4945 u76 76) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1923,(R (R Z5517 u26 26) u90 90),Z1923,Z1923⟩,⟨Z2694,Z6720,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z200 1),Z3733,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5108 u26 26) u90 90),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2136,(R Z5755 u102 102),Z2136,Z2136⟩,⟨Z2877,Z6931,Z2877,Z2877⟩⟩,⟨⟨Z390,Z3886,Z390,Z390⟩,⟨(R Z1388 u95 95),(R Z5268 u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2350,Z5870,Z2350,Z2350⟩,⟨(R u127 Z3063 127),Z7126,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4780,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1734,(R Z5391 u86 86),Z1734,Z1734⟩,⟨(R u113 Z2528 113),(R Z6380 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3237 63),(R (R Z7448 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,Z7732,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4975 u26 26) u76 76) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1990,(R (R Z5547 u26 26) u90 90),Z1990,Z1990⟩,⟨(R u113 Z2738 113),(R Z6793 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z256,Z3765,Z256,Z256⟩,⟨Z1129,(R Z5159 u102 102),Z1129,Z1129⟩,⟨Z2170,Z5787,Z2170,Z2170⟩,⟨(R u49 Z2929 49),(R Z6955 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4257 u26 26) u86 86) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,(R (R (R Z5313 u26 26) u86 86) u90 90),Z1447,Z1447⟩,⟨Z2366,Z6019,Z2366,Z2366⟩,⟨(R (R Z3122 u108 108) u128 128),(R (R Z7165 u44 44) u108 108),(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨Z691,(R (R Z4799 u26 26) u90 90),Z691,Z691⟩,⟨Z1786,(R Z5413 u86 86),Z1786,Z1786⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6503,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 Z3269 63),(R Z7509 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,Z7764,(R u65 Z115 65)⟩,⟨Z960,(R (R Z5027 u76 76) u102 102),Z960,Z960⟩,⟨(R u104 Z2065 104),(R (R Z5563 u26 26) u90 90),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2775,Z6836,Z2775,Z2775⟩⟩,⟨⟨Z300,Z3823,Z300,Z300⟩,⟨Z1188,Z5184,Z1188,Z1188⟩,⟨(R Z2212 u44 44),(R Z5808 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2976,(R (R Z6996 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4405 u26 26) u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1497 u95 95),(R (R (R Z5334 u26 26) u86 86) u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2397,Z6108,Z2397,Z2397⟩,⟨(R u127 Z3164 127),(R (R Z7338 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z712,Z4865,Z712,Z712⟩,⟨Z1822,Z5431,Z1822,Z1822⟩,⟨(R u113 Z2624 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3359,(R Z7544 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z159,Z3675,(R (R Z7836 u44 44) u108 108),Z159⟩,⟨(R Z996 u18 18),Z5066,(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2096,(R (R Z5581 u26 26) u90 90),Z2096,Z2096⟩,⟨(R u63 Z2826 63),Z6882,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3864,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5212,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2318,Z5840,Z2318,Z2318⟩,⟨(R Z3016 u90 90),Z7035,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z573,(R (R Z4742 u76 76) u102 102),Z573,Z573⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z5361 u86 86),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R Z2477 u44 44),Z6256,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3211,Z7397,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z732 15),(R Z4919 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1875,(R Z5479 u102 102),Z1875,Z1875⟩,⟨Z2670,(R (R Z6679 u44 44) u108 108),Z2670,Z2670⟩,⟨Z3436,(R (R Z7592 u44 44) u108 108),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,Z7687,(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R (R Z4950 u76 76) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1932,(R (R Z5522 u26 26) u90 90),Z1932,Z1932⟩,⟨Z2698,Z6730,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z213 1),Z3741,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1075 u81 81),(R (R Z5113 u26 26) u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2144,(R Z5760 u102 102),Z2144,Z2144⟩,⟨(R Z2883 u40 40),Z6936,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z3995 u26 26) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1393 u95 95),Z5273,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2354,Z5972,Z2354,Z2354⟩,⟨Z3082,Z7133,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4785 u26 26) u86 86) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1753,(R Z5398 u86 86),Z1753,Z1753⟩,⟨(R u113 Z2537 113),(R Z6388 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3244 63),(R (R Z7479 u44 44) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R (R Z7743 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R Z4981 u76 76),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R u104 Z2004 104),(R (R (R Z5551 u26 26) u90 90) u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2745 113),(R Z6798 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z263,Z3773,Z263,Z263⟩,⟨Z1155,(R Z5164 u102 102),Z1155,Z1155⟩,⟨Z2180,(R Z5792 u102 102),Z2180,Z2180⟩,⟨(R u113 Z2943 113),Z6959,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4273 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1466,(R Z5320 u86 86),Z1466,Z1466⟩,⟨Z2375,Z6052,Z2375,Z2375⟩,⟨(R u63 Z3126 63),Z7170,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z695,(R (R Z4816 u26 26) u90 90),Z695,Z695⟩,⟨Z1791,(R (R Z5418 u26 26) u90 90),Z1791,Z1791⟩,⟨(R u113 Z2575 113),Z6527,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3318,(R Z7523 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,Z7768,(R u65 Z126 65)⟩,⟨(R Z966 u81 81),(R Z5034 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u104 Z2075 104),(R (R Z5567 u26 26) u90 90),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2790,Z6846,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z309 15),Z3830,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1195,(R Z5193 u86 86),Z1195,Z1195⟩,⟨Z2231,(R Z5812 u102 102),Z2231,Z2231⟩,⟨(R Z2990 u26 26),Z7000,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z512,(R (R Z4411 u26 26) u90 90),Z512,Z512⟩,⟨Z1509,(R (R (R Z5338 u26 26) u86 86) u90 90),Z1509,Z1509⟩,⟨Z2401,Z6131,Z2401,Z2401⟩,⟨Z3177,Z7351,Z3177,Z3177⟩⟩,⟨⟨Z716,(R Z4872 u102 102),Z716,Z716⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5464 u102 102),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2635 113),(R (R Z6612 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3380,(R Z7556 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z165,Z3684,(R (R Z7843 u44 44) u108 108),Z165⟩,⟨Z1004,(R Z5085 u86 86),Z1004,Z1004⟩,⟨Z2108,(R (R Z5585 u26 26) u90 90),Z2108,Z2108⟩,⟨(R u127 Z2841 127),Z6889,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z356,Z3874,Z356,Z356⟩,⟨Z1341,(R (R Z5222 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2328,Z5847,Z2328,Z2328⟩,⟨(R u63 Z3025 63),(R Z7068 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4752 u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R Z5378 u86 86),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6312,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3221,(R Z7407 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1891,Z5490,Z1891,Z1891⟩,⟨Z2678,(R (R Z6684 u44 44) u108 108),Z2678,Z2678⟩,⟨Z3452,(R (R Z7623 u44 44) u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3533,Z7695,(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z765 15),(R (R Z4957 u76 76) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1942,(R (R Z5527 u26 26) u90 90),Z1942,Z1942⟩,⟨(R u49 Z2706 49),Z6768,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3756,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1084,Z5150,Z1084,Z1084⟩,⟨Z2154,Z5769,Z2154,Z2154⟩,⟨(R u104 Z2888 104),Z6944,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4116 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,(R Z5281 u102 102),Z1404,Z1404⟩,⟨Z2358,Z5995,Z2358,Z2358⟩,⟨(R Z3096 u44 44),(R (R Z7140 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z669,(R (R Z4790 u86 86) u102 102),Z669,Z669⟩,⟨(R Z1763 u102 102),(R Z5402 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2543 49),Z6412,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3255 127),Z7486,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,Z7755,(R u65 Z70 65)⟩,⟨Z917,(R (R Z5012 u76 76) u102 102),Z917,Z917⟩,⟨(R u104 Z2010 104),(R (R (R Z5555 u26 26) u90 90) u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2763,(R Z6804 u88 88),Z2763,Z2763⟩⟩,⟨⟨Z275,Z3795,Z275,Z275⟩,⟨Z1174,Z5173,Z1174,Z1174⟩,⟨(R Z2184 u108 108),(R Z5797 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2953 113),Z6980,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z470,(R (R Z4316 u26 26) u90 90),Z470,Z470⟩,⟨Z1478,(R Z5325 u86 86),Z1478,Z1478⟩,⟨Z2381,Z6080,Z2381,Z2381⟩,⟨(R u63 Z3139 63),Z7305,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z703,(R (R Z4820 u26 26) u90 90),Z703,Z703⟩,⟨Z1809,(R (R Z5423 u26 26) u90 90),Z1809,Z1809⟩,⟨(R u49 Z2596 49),(R (R Z6551 u44 44) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3324,(R Z7528 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R (R Z7809 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z976,(R Z5049 u76 76),Z976,Z976⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z5571 u26 26) u90 90),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6860,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3847,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1205,(R Z5198 u86 86),Z1205,Z1205⟩,⟨(R Z2238 u108 108),Z5817,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3002,Z7014,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4416 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u96 Z1530 96),(R Z5344 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6148,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3198,Z7361,Z3198,Z3198⟩⟩,⟨⟨Z720,Z4888,Z720,Z720⟩,⟨(R u104 Z1851 104),Z5468,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2652,Z6628,Z2652,Z2652⟩,⟨Z3395,(R (R (R Z7560 u44 44) u88 88) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z183,Z3699,(R (R Z7847 u44 44) u108 108),Z183⟩,⟨(R u82 Z1012 82),(R Z5093 u102 102),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2121,(R Z5620 u102 102),Z2121,Z2121⟩,⟨(R u127 Z2850 127),Z6897,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z370,Z3878,Z370,Z370⟩,⟨Z1366,(R (R Z5228 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2339,Z5851,Z2339,Z2339⟩,⟨(R u127 Z3045 127),(R Z7091 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z618,Z4761,Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5382 u86 86) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),(R (R Z6332 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3225 u128 128),(R (R Z7418 u44 44) u108 108),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4933 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1896,Z5507,Z1896,Z1896⟩,⟨Z2684,Z6696,Z2684,Z2684⟩,⟨Z3460,Z7641,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31361 ok31361)
