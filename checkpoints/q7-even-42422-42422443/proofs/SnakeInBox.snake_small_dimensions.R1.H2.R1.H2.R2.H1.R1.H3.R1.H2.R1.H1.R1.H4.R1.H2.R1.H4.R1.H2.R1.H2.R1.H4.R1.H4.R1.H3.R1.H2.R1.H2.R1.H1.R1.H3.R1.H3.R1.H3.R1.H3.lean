import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s25719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178869) (lf 57349) (lf 57349)) (node (lf 7315365933) (lf 105564391079976) (lf 7315365933) (lf 7315365933)) (node (lf 63227757748243) (lf 936857586962661446) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980549861) (lf 9002956974950468698186) (lf 16980549861) (lf 16980549861))) (node (node (lf 9887652990688889487364) (lf 819747502097350696) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076653868811560468630) (lf 9298023806540972556346) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2072797) (lf 9002893888271801679880) (lf 2072797) (lf 2072797)) (lf 141304224719085)) (node (node (lf 1269787) (lf 1135012670153392192) (lf 1269787) (lf 1269787)) (node (lf 1135012671898730668) (lf 1004410478438940684) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 6912794663) (lf 127554758180906) (lf 6912794663) (lf 6912794663)) (lf 3293449)) (node (node (lf 30239724216359) (lf 8265123208911926280208) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 14764728412) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 129756331606096) (lf 1957999) (lf 1957999)) (lf 3547567))) (node (node (node (lf 106501) (lf 3383707) (lf 106501) (lf 106501)) (node (lf 11142112669538808283150) (lf 1008900880973856812) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 134155184259268) (lf 1004423676739420234) (lf 134155184259268) (lf 134155184259268)) (lf 16577650871)) (node (node (lf 11745239183) (lf 927836092177694764) (lf 11745239183) (lf 11745239183)) (node (lf 1531963) (lf 138552827412566) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 134149814779916) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1007679)) (node (node (lf 10478164998020239958042) (lf 1008919577168183374) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 96718788228421268288241696) (lf 1004406082137194534) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1621357445551783976) (lf 114361155321906) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3490077)) (node (node (lf 7046766631) (lf 1008901980485435420) (lf 7046766631) (lf 7046766631)) (node (lf 14832771213) (lf 1004413779524010034) (lf 14832771213) (lf 14832771213)) (node (lf 1974385) (lf 7231952437086679138354) (lf 1974385) (lf 1974385)) (lf 3342667))) (node (node (node (lf 13356032135) (lf 10939924496) (lf 13356032135) (lf 13356032135)) (node (lf 102266796662946) (lf 8265105209906579554348) (lf 102266796662946) (lf 102266796662946)) (node (lf 23086235737) (lf 122610311200856) (lf 23086235737) (lf 23086235737)) (lf 8389615675)) (node (node (lf 114908697059469) (lf 131952334995508) (lf 114908697059469) (lf 114908697059469)) (node (lf 138001260044443) (lf 122608163479612) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 103365233573926) (lf 1990887) (lf 1990887)) (lf 1958079)) (node (node (lf 1564827) (lf 1135030262339436640) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 1004411579963850794) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 108864268189756) (lf 16040960235) (lf 16040960235)) (lf 3326247)) (node (node (lf 1044936279962468488) (lf 1135012667535654940) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028197556295) (lf 1099000916973879352) (lf 61028197556295) (lf 61028197556295)) (node (lf 1085498367919587536) (lf 7748515317645549535288) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3359067))) (node (node (node (lf 5033517067) (lf 102265520603164) (lf 5033517067) (lf 5033517067)) (node (lf 65424767508503) (lf 864793387331960884) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810525) (lf 103363220307976) (lf 1810525) (lf 1810525)) (lf 68727732084797)) (node (node (lf 3691175955) (lf 1135014320695902262) (lf 3691175955) (lf 3691175955)) (node (lf 68723570860061) (lf 1004417075240370184) (lf 68723570860061) (lf 68723570860061)) (node (lf 893029) (lf 7674728331454972461094) (lf 893029) (lf 893029)) (lf 17248952545)) (node (node (lf 1581217) (lf 774698304234946576) (lf 1581217) (lf 1581217)) (node (lf 1035941177349128326) (lf 13154902084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314407980) (lf 129755526299716) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3424567)) (node (node (lf 102816082649227) (lf 6862963506918730334248) (lf 102816082649227) (lf 102816082649227)) (node (lf 53331750412305) (lf 909834883244310596) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 7748542341442337062972) (lf 16577880243) (lf 16577880243)) (lf 3342691)))) (node (node (node (node (lf 90119) (lf 3309941) (lf 90119) (lf 90119)) (node (lf 103915460059277) (lf 119858042454056) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698602707) (lf 1004423676470984774) (lf 14698602707) (lf 14698602707)) (lf 2023543)) (node (node (lf 95117487743115) (lf 13087604776) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737953558569) (lf 119859653066816) (lf 35737953558569) (lf 35737953558569)) (node (lf 778327) (lf 6936741460621285212172) (lf 778327) (lf 778327)) (lf 139104664527037)) (node (node (lf 6107144219) (lf 14631067738) (lf 6107144219) (lf 6107144219)) (node (lf 138551351550124) (lf 909804096918732812) (lf 138551351550124) (lf 138551351550124)) (node (lf 15638257831) (lf 6936804527508742930474) (lf 15638257831) (lf 15638257831)) (lf 3244301)) (node (node (lf 100616656707719) (lf 774711497837576220) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906513099) (lf 15838576703) (lf 15906513099) (lf 15906513099)) (node (lf 7584210991) (lf 129756465823826) (lf 7584210991) (lf 7584210991)) (lf 3260741))) (node (node (node (lf 1543577607) (lf 92369916026920) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971431) (lf 100067101294636) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106587159) (lf 1004418179583852624) (lf 48934106587159) (lf 48934106587159)) (lf 17248985321)) (node (node (lf 11745222791) (lf 1135001675037114412) (lf 11745222791) (lf 11745222791)) (node (lf 32439015923739) (lf 131956428636256) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 7305757406889440149516) (lf 876645) (lf 876645)) (lf 2105591)) (node (node (lf 270363) (lf 1135020368882270286) (lf 270363) (lf 270363)) (node (lf 869299194305118368) (lf 1004418176765280294) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175145189) (lf 134152364916786) (lf 16175145189) (lf 16175145189)) (lf 3473695)) (node (node (lf 3825541129) (lf 113254932578332) (lf 3825541129) (lf 3825541129)) (node (lf 15906414733) (lf 1004423675128807474) (lf 15906414733) (lf 15906414733)) (node (lf 13577312605488510992464) (lf 8707691962986127622194) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3490127))) (node (node (node (lf 9740061023700435124228) (lf 963877532305375248) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3825639475) (lf 9298140892434703007788) (lf 3825639475) (lf 3825639475)) (node (lf 67626072694859) (lf 1062970465587028060) (lf 67626072694859) (lf 67626072694859)) (lf 16980599027)) (node (node (lf 114909770817673) (lf 864791194952532022) (lf 114909770817673) (lf 114909770817673)) (node (lf 9224227824150619963546) (lf 12818907144) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925283) (lf 120957419880486) (lf 1925283) (lf 1925283)) (lf 8658067553)) (node (node (lf 1826967) (lf 864770297587531792) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 122606955724842) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 12617187388) (lf 16040943819) (lf 16040943819)) (lf 3309867)) (node (node (lf 32438747504683) (lf 16107044892) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929432590) (lf 891817742196850748) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 9002947957855609290808) (lf 1990771) (lf 1990771)) (lf 3244381))) (node (node (node (lf 13624254603) (lf 113260637044764) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 1135012667535654964) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057693) (lf 115457848393736) (lf 68725987057693) (lf 68725987057693)) (lf 68727329366077)) (node (node (lf 1761431) (lf 981886984287633466) (lf 1761431) (lf 1761431)) (node (lf 35738221912093) (lf 1062954524547579912) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906709733) (lf 8560226090190170095654) (lf 15906709733) (lf 15906709733)) (lf 3187075)) (node (node (lf 15101075617) (lf 981863889644191760) (lf 15101075617) (lf 15101075617)) (node (lf 58829979639883) (lf 14966898758) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177963) (lf 127556637229126) (lf 16175177963) (lf 16175177963)) (lf 3359035)) (node (node (lf 8633913991695816810658) (lf 8043555127638289121320) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1513271052884099088) (lf 945863679390810175) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 9224480056519836713138) (lf 8707854098070271393852) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3178861)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 103365704237196) (lf 8265069178910537269288) (lf 103365704237196) (lf 103365704237196)) (node (lf 16443482323) (lf 936859785985917002) (lf 16443482323) (lf 16443482323)) (lf 2023667)) (node (node (lf 94567664820362) (lf 1080956280485314600) (lf 94567664820362) (lf 94567664820362)) (node (lf 12953526455) (lf 9298239982621621616704) (lf 12953526455) (lf 12953526455)) (node (lf 1827031) (lf 103363488743436) (lf 1827031) (lf 1827031)) (lf 9445872513900345131196)) (node (node (lf 14698111115) (lf 16107462768) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 1004417075508805644) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 8707709972986590625834) (lf 16577781927) (lf 16577781927)) (lf 3408145)) (node (node (lf 6715398561535624495238) (lf 1134999473395925020) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13624713357) (lf 16376127604) (lf 13624713357) (lf 13624713357)) (node (lf 16175194319) (lf 16375513176) (lf 16175194319) (lf 16175194319)) (lf 3211591))) (node (node (node (lf 9597689991) (lf 89619861569552) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260750) (lf 105564659515436) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553951430) (lf 1098992671106433104) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140753999134952)) (node (node (lf 1187857) (lf 102265520603188) (lf 1187857) (lf 1187857)) (node (lf 103916399648939) (lf 9298122896727891165262) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 7748515293456293724172) (lf 942187) (lf 942187)) (lf 2056439)) (node (node (lf 86441664369572614215221262) (lf 1135024766928781398) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1597507) (lf 1099000915765919782) (lf 1597507) (lf 1597507)) (node (lf 1080992019110461608) (lf 111063023042616) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3195173)) (node (node (lf 10920940896786378440712) (lf 138546787024924) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1062963874826322060) (lf 860290895269298232) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 132507192107241) (lf 9002857882564526833714) (lf 132507192107241) (lf 132507192107241)) (lf 3342673))) (node (node (node (lf 92918464454791) (lf 1080953530431176720) (lf 92918464454791) (lf 92918464454791)) (node (lf 4094107701) (lf 105564793733166) (lf 4094107701) (lf 4094107701)) (node (lf 120410684874907) (lf 7231754255613330292744) (lf 120410684874907) (lf 120410684874907)) (lf 16846315739)) (node (node (lf 936836693155233932) (lf 963870386754863158) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 35738222026797) (lf 860288693024784392) (lf 35738222026797) (lf 35738222026797)) (node (lf 8929278100447367282850) (lf 6936777503711955402790) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8657838145)) (node (node (lf 1318945) (lf 1080943082922541072) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1099000916034355242) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 134153036005436) (lf 15772246187) (lf 15772246187)) (lf 3408175)) (node (node (lf 10994736874783114616842) (lf 1080983764853276700) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 113813078204559) (lf 122608163684412) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896979) (lf 7748515319844572790844) (lf 7986896979) (lf 7986896979)) (lf 3408225))) (node (node (node (lf 13624369291) (lf 119859854393372) (lf 13624369291) (lf 13624369291)) (node (lf 135802102669491) (lf 15033172020) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101305051) (lf 129751499767816) (lf 15101305051) (lf 15101305051)) (lf 114852675792889672658288700)) (node (node (lf 1237129) (lf 1135009371618508858) (lf 1237129) (lf 1237129)) (node (lf 68723570810925) (lf 1004393985764278284) (lf 68723570810925) (lf 68723570810925)) (node (lf 15906676933) (lf 103365502009386) (lf 15906676933) (lf 15906676933)) (lf 3285391)) (node (node (lf 3557138473) (lf 8265006115321614434320) (lf 3557138473) (lf 3557138473)) (node (lf 12175328513094792527882) (lf 13960208464) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177957) (lf 13556711498) (lf 16175177957) (lf 16175177957)) (lf 3506491)) (node (node (lf 1417261) (lf 95668786282536) (lf 1417261) (lf 1417261)) (node (lf 132505178595473) (lf 990899676537126980) (lf 132505178595473) (lf 132505178595473)) (node (lf 1675407238955417700) (lf 7748524331441874059332) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3342701)))) (node (node (node (node (lf 106663500660870) (lf 3416479) (lf 106663500660870) (lf 106663500660870)) (node (lf 129754989961356) (lf 819749693805723692) (lf 129754989961356) (lf 129754989961356)) (node (lf 2007251) (lf 1004418179181199434) (lf 2007251) (lf 2007251)) (lf 16577880279)) (node (node (lf 3154239499) (lf 837764099630121004) (lf 3154239499) (lf 3154239499)) (node (lf 12953526441) (lf 131955220676686) (lf 12953526441) (lf 12953526441)) (node (lf 106390194929471084095471648) (lf 9395961868) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 9445872510601273245884)) (node (node (lf 51129237069837) (lf 16913031292) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564847) (lf 1004396186532397094) (lf 1564847) (lf 1564847)) (node (lf 1621357445551800420) (lf 101167015591986) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3391763)) (node (node (lf 8486322024707295297670) (lf 1008900880973791260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832771269) (lf 1004406082942500914) (lf 14832771269) (lf 14832771269)) (node (lf 16040911055) (lf 129757942218856) (lf 16040911055) (lf 16040911055)) (lf 3162443))) (node (node (node (lf 11208351879) (lf 107212047810576) (lf 11208351879) (lf 11208351879)) (node (lf 32439284441139) (lf 119858310889516) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 1004423677276291154) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140753999036600)) (node (node (lf 10035389081661512728588) (lf 1597492) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 138001394393259) (lf 8855446081551400173658) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 6936741474914936373286) (lf 1990885) (lf 1990885)) (lf 2023663)) (node (node (lf 1564833) (lf 1135026963804553306) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 1004400584847409194) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 127555697705016) (lf 7315742763) (lf 7315742763)) (lf 3326245)) (node (node (lf 128105521160329) (lf 1135009369000722460) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695823) (lf 1004418177973239864) (lf 1695823) (lf 1695823)) (node (lf 132507057856721) (lf 9003056040948131495986) (lf 132507057856721) (lf 132507057856721)) (lf 3293523))) (node (node (node (lf 1138699) (lf 10939170844) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 123156980039726) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 9002758780282980319240) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16846119099)) (node (node (lf 5570256915) (lf 1008906383028650038) (lf 5570256915) (lf 5570256915)) (node (lf 33539064504349) (lf 1004410478170505224) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258181) (lf 8117414160427787976742) (lf 7047258181) (lf 7047258181)) (lf 17249050817)) (node (node (lf 4362346513) (lf 92368640737296) (lf 4362346513) (lf 4362346513)) (node (lf 127008023109831) (lf 14966784056) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930661) (lf 115461874925636) (lf 68727060930661) (lf 68727060930661)) (lf 3162419)) (node (node (lf 129204361732267) (lf 1135039055815114780) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125265038) (lf 1062954528037240892) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846332147) (lf 7453376421863937851452) (lf 16846332147) (lf 16846332147)) (lf 3539297))) (node (node (node (lf 15944059559947) (lf 138549404860444) (lf 15944059559947) (lf 15944059559947)) (node (lf 7010591510958326464662) (lf 123157516910646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353243) (lf 9002839845076273135624) (lf 16980353243) (lf 16980353243)) (lf 139105067245805)) (node (node (lf 1515681) (lf 927847087293972544) (lf 1515681) (lf 1515681)) (node (lf 139101174472891) (lf 14966423564) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274567) (lf 114360618450986) (lf 7047274567) (lf 7047274567)) (lf 3350935)) (node (node (lf 1315106069726691332) (lf 123154966773776) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 15772278987) (lf 1564760) (lf 15772278987) (lf 15772278987)) (node (lf 16980484325) (lf 115462680232016) (lf 16980484325) (lf 16980484325)) (lf 3440961)) (node (node (lf 33538124898317) (lf 963862685005807656) (lf 33538124898317) (lf 33538124898317)) (node (lf 132506252353681) (lf 1098986074036666436) (lf 132506252353681) (lf 132506252353681)) (node (lf 1675407238955302964) (lf 8707908145663846449220) (lf 1675407238955302964) (lf 1675407238955302964)) (lf 3457393))))) (node (node (node (node (node (lf 90117) (lf 3195253) (lf 90117) (lf 90117)) (node (lf 7315234829) (lf 8265006128515753967656) (lf 7315234829) (lf 7315234829)) (node (lf 12470512453668972421186) (lf 1004417079401119814) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2072821)) (node (node (lf 9887652997286160605194) (lf 837761900606865448) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1515577) (lf 131953878499386) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 8560226073697495678984) (lf 1826911) (lf 1826911)) (lf 141304224719037)) (node (node (lf 1946378259) (lf 13825761358) (lf 1946378259) (lf 1946378259)) (node (lf 138551351550138) (lf 891817738975625228) (lf 138551351550138) (lf 138551351550138)) (node (lf 16040927463) (lf 129753781469226) (lf 16040927463) (lf 16040927463)) (lf 3326217)) (node (node (lf 10847144912192706764806) (lf 9298140877041540218896) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8634058124478159274122) (lf 14967079004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211051) (lf 134154378182736) (lf 7584211051) (lf 7584211051)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 1135001672419278892) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 1099000918181838922) (lf 1761367) (lf 1761367)) (lf 16577896681)) (node (node (lf 13892722831) (lf 981879287706239020) (lf 13892722831) (lf 13892722831)) (node (lf 33539064487979) (lf 123159932829786) (lf 33539064487979) (lf 33539064487979)) (node (lf 9445746397716005126304) (lf 6789203536828359393292) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 909375)) (node (node (lf 85837127663781805736280076) (lf 1008919579315667022) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601568) (lf 1004410480183771174) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175145191) (lf 11946098738) (lf 16175145191) (lf 16175145191)) (lf 3522845)) (node (node (lf 31338833174537) (lf 102258474123292) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906513037) (lf 936853737799548978) (lf 15906513037) (lf 15906513037)) (node (lf 62129722695761) (lf 7305739413381651562546) (lf 62129722695761) (lf 62129722695761)) (lf 3359055))) (node (node (node (lf 7305658333200028598407) (lf 13087408144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1089973376620322978) (lf 8855401020266358947884) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278219) (lf 129749620613208) (lf 51133398278219) (lf 51133398278219)) (lf 8255332443)) (node (node (lf 114908697059465) (lf 138549404860468) (lf 114908697059465) (lf 114908697059465)) (node (lf 7010609527555859234970) (lf 860264503768612872) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 107763280150566) (lf 1892547) (lf 1892547)) (lf 9445859000902036996286)) (node (node (lf 1826971) (lf 1135030264486920288) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 1004413778987139114) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 111063291478076) (lf 16846266603) (lf 16846266603)) (lf 3424553)) (node (node (lf 1044936279962468488) (lf 13825064988) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 43435743043599) (lf 882810542942093372) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153054011731837136) (lf 7453376419664914595896) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3391835))) (node (node (node (lf 9597722763) (lf 105564055535644) (lf 9597722763) (lf 9597722763)) (node (lf 30239992635415) (lf 12482723892) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057755) (lf 107761266884616) (lf 68725987057755) (lf 68725987057755)) (lf 68727732019293)) (node (node (lf 5838921751) (lf 864793393975787578) (lf 5838921751) (lf 5838921751)) (node (lf 35738221977645) (lf 1004418174752014344) (lf 35738221977645) (lf 35738221977645)) (node (lf 7852564549) (lf 8707745999584586399782) (lf 7852564549) (lf 7852564549)) (lf 17248952513)) (node (node (lf 1843361) (lf 94567664025616) (lf 1843361) (lf 1843361)) (node (lf 1035945575395639430) (lf 13154115652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788191944845590572) (lf 134153572876356) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3506487)) (node (node (lf 129205167055019) (lf 7084324435803647606824) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843434513) (lf 1004413780731969604) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 7748569363040101335100) (lf 16846315731) (lf 16846315731)) (lf 3211625)))) (node (node (node (node (lf 155655) (lf 3342709) (lf 155655) (lf 155655)) (node (lf 130304812884139) (lf 123156577386536) (lf 130304812884139) (lf 130304812884139)) (node (lf 16309215443) (lf 1062958376529264710) (lf 16309215443) (lf 16309215443)) (lf 7986896983)) (node (node (lf 9731940491) (lf 981877088682983464) (lf 9731940491) (lf 9731940491)) (node (lf 35737953542185) (lf 123158187999296) (lf 35737953542185) (lf 35737953542185)) (node (lf 778319) (lf 7674611223571009454092) (lf 778319) (lf 778319)) (lf 139104664395965)) (node (node (lf 3959644179) (lf 14631329882) (lf 3959644179) (lf 3959644179)) (node (lf 532543) (lf 1004413776973873164) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 7305739408983605051434) (lf 16040911047) (lf 16040911047)) (lf 3293453)) (node (node (lf 127005875314855) (lf 864783491727163420) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027415693) (lf 15839256684) (lf 14027415693) (lf 14027415693)) (node (lf 7449731119) (lf 14764703832) (lf 7449731119) (lf 7449731119)) (lf 3293509))) (node (node (node (lf 2617319431) (lf 102265520676922) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971407) (lf 7084387488397454164012) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426915254343) (lf 122609505861712) (lf 65426915254343) (lf 65426915254343)) (lf 17248985273)) (node (node (lf 13892706439) (lf 11678277678) (lf 13892706439) (lf 13892706439)) (node (lf 67623924949035) (lf 138553498501216) (lf 67623924949035) (lf 67623924949035)) (node (lf 942181) (lf 7748479264659274694668) (lf 942181) (lf 942181)) (lf 2105583)) (node (node (lf 270351) (lf 981902379597906006) (lf 270351) (lf 270351)) (node (lf 9445602264933595545760) (lf 122606687289382) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132506789388457) (lf 103366441533496) (lf 132506789388457) (lf 132506789388457)) (lf 3490079)) (node (node (lf 7046897705) (lf 119852807651356) (lf 7046897705) (lf 7046897705)) (node (lf 15906611341) (lf 1044940128856637490) (lf 15906611341) (lf 15906611341)) (node (lf 13577380161132323242064) (lf 9002839868166017318962) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3539279))) (node (node (node (lf 1188972292462395396) (lf 981874338628845584) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 64325255864371) (lf 9298167914032467279916) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961242) (lf 1099005865245966440) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16980599019)) (node (node (lf 720655664502898824) (lf 12215148598) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9224227823600260169882) (lf 14966390792) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 127554489745446) (lf 1990851) (lf 1990851)) (lf 8658067521)) (node (node (lf 1564815) (lf 9663905808) (lf 1564815) (lf 1564815)) (node (lf 1459221259480481796) (lf 990885382885965866) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 120958896275516) (lf 16040943787) (lf 16040943787)) (lf 3326251)) (node (node (lf 25841543503883) (lf 16912449564) (lf 25841543503883) (lf 25841543503883)) (node (lf 114912858300615) (lf 1004411581171810364) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986913395) (lf 9003074058645175894072) (lf 7986913395) (lf 7986913395)) (lf 3277149))) (node (node (node (lf 11476787339) (lf 113262784528412) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 13825065012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846489067610) (lf 9127526408) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 68727329235005)) (node (node (lf 12282159239) (lf 1008908582051905594) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311917) (lf 1062972116733624328) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443580645) (lf 8707854085975643488294) (lf 16443580645) (lf 16443580645)) (lf 3195139)) (node (node (lf 1368227) (lf 1134986279256490000) (lf 1368227) (lf 1368227)) (node (lf 50033081278475) (lf 13557555274) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980484331) (lf 129755660517446) (lf 16980484331) (lf 16980484331)) (lf 3391803)) (node (node (lf 8633859947400709554314) (lf 8264916056523206393896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101206735) (lf 945863680263340100) (lf 15101206735) (lf 15101206735)) (node (lf 2007157) (lf 9003002003250161090620) (lf 2007157) (lf 2007157)) (lf 3195245)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 129754989961386) (lf 8855364989270316662824) (lf 129754989961386) (lf 129754989961386)) (node (lf 1810643) (lf 936859779543466058) (lf 1810643) (lf 1810643)) (lf 2023655)) (node (node (lf 1171471) (lf 1134999476013858856) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 117661569302606) (lf 12416639145) (lf 12416639145)) (node (lf 1827023) (lf 107761535320076) (lf 1827023) (lf 1827023)) (lf 9445872513900345000124)) (node (node (lf 14698373275) (lf 16107724912) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 122604942458892) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 9002902914162754109482) (lf 15503777959) (lf 15503777959)) (lf 3457297)) (node (node (lf 8486322024707362447522) (lf 94561490010140) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906611403) (lf 16375513183) (lf 15906611403) (lf 15906611403)) (node (lf 16175194287) (lf 127558113624156) (lf 16175194287) (lf 16175194287)) (lf 3227975))) (node (node (node (lf 10134560903) (lf 756694357259911184) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664227982) (lf 9298023798844391161900) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 999917328870719638) (lf 1099000918584492112) (lf 999917328870719638) (lf 999917328870719638)) (lf 1153056760913526968)) (node (node (lf 9346855575561) (lf 105564055535668) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916399648923) (lf 9298167932724164952142) (lf 103916399648923) (lf 103916399648923)) (node (lf 13060808272824844976194) (lf 9002902897670079692812) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 2056431)) (node (node (lf 1319067) (lf 1008926174237950042) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 12819185706) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 114361557975096) (lf 1925227) (lf 1925227)) (lf 3227941)) (node (node (lf 101716168335497) (lf 12214255644) (lf 101716168335497) (lf 101716168335497)) (node (lf 1062970472298791052) (lf 882810542673657912) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 132507192107217) (lf 9002902918560800620594) (lf 132507192107217) (lf 132507192107217)) (lf 3162451))) (node (node (node (lf 11342520455) (lf 1134996725959720976) (lf 11342520455) (lf 11342520455)) (node (lf 7852204085) (lf 113261375242286) (lf 7852204085) (lf 7852204085)) (node (lf 138003407855771) (lf 91268592222216) (lf 138003407855771) (lf 138003407855771)) (lf 16846315707)) (node (node (lf 936836693155233928) (lf 963877534855512118) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35738222026781) (lf 1004403881100640264) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 6936804525309719674918) (lf 1876069) (lf 1876069)) (lf 2105597)) (node (node (lf 2214830097) (lf 1134986279256293392) (lf 2214830097) (lf 2214830097)) (node (lf 47834057990151) (lf 12819251250) (lf 47834057990151) (lf 47834057990151)) (node (lf 9224444023324234301610) (lf 108864805060676) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457327)) (node (node (lf 10994736881380184383498) (lf 1135026961187029020) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 8781650092566125297862) (lf 990895278490615868) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986896947) (lf 8117450201319434911804) (lf 7986896947) (lf 7986896947)) (lf 3473761))) (node (node (node (lf 13624500363) (lf 123156241842204) (lf 13624500363) (lf 13624500363)) (node (lf 101717107859607) (lf 16107044916) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218715) (lf 134149546344456) (lf 139103322218715) (lf 139103322218715)) (lf 114852675792889672121417788)) (node (node (lf 1515671) (lf 1135014320964337722) (lf 1515671) (lf 1515671)) (node (lf 68723570810909) (lf 860280996711710732) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 107763548586026) (lf 1892455) (lf 1892455)) (lf 3293443)) (node (node (lf 3557105669) (lf 9298023783451228373008) (lf 3557105669) (lf 3557105669)) (node (lf 12175328519691862294538) (lf 13959422032) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980517101) (lf 120959835799626) (lf 16980517101) (lf 16980517101)) (lf 3350935)) (node (node (lf 4094009387) (lf 864783491727261736) (lf 4094009387) (lf 4094009387)) (node (lf 16175079633) (lf 1004423676336767044) (lf 16175079633) (lf 16175079633)) (node (lf 1675407238955417652) (lf 9002902928456405270596) (lf 1675407238955417652) (lf 1675407238955417652)) (lf 3285391)))) (node (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 837764092583641132) (lf 1433647) (lf 1433647)) (node (lf 1810629) (lf 111057050468426) (lf 1810629) (lf 1810629)) (lf 16577880247)) (node (node (lf 5301985295) (lf 864785697394393132) (lf 5301985295) (lf 5301985295)) (node (lf 12953526441) (lf 138552290541646) (lf 12953526441) (lf 12953526441)) (node (lf 106390194929471083827036192) (lf 120955675049996) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 1056891)) (node (node (lf 51131384569869) (lf 963883583041880142) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581121) (lf 12819152934) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040680) (lf 103366038880306) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375389)) (node (node (lf 1384489) (lf 1135001672419213340) (lf 1384489) (lf 1384489)) (node (lf 15906513093) (lf 882810542271004722) (lf 15906513093) (lf 15906513093)) (node (lf 16040911023) (lf 134155988795496) (lf 16040911023) (lf 16040911023)) (lf 3195211))) (node (node (node (lf 13355835527) (lf 819744752043212816) (lf 13355835527) (lf 13355835527)) (node (lf 63225878437907) (lf 123156845821996) (lf 63225878437907) (lf 63225878437907)) (node (lf 189122443157590) (lf 1062972121699680338) (lf 189122443157590) (lf 189122443157590)) (lf 140753864818872)) (node (node (lf 10035389081661512728584) (lf 113262784528436) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 138001394393243) (lf 9298167939321234718810) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876163) (lf 8707628905994274553894) (lf 1876163) (lf 1876163)) (lf 2023647)) (node (node (lf 1826977) (lf 1135026965952036954) (lf 1826977) (lf 1826977)) (node (lf 1614019) (lf 882798991828877354) (lf 1614019) (lf 1614019)) (node (lf 7449960523) (lf 129754720993336) (lf 7449960523) (lf 7449960523)) (lf 3162407)) (node (node (lf 101166412513416) (lf 12885426204) (lf 101166412513416) (lf 101166412513416)) (node (lf 44535523139655) (lf 1004423675531460664) (lf 44535523139655) (lf 44535523139655)) (node (lf 141303419347153) (lf 9002857885863061717048) (lf 141303419347153) (lf 141303419347153)) (lf 3211609))) (node (node (node (lf 2885787659) (lf 13086654492) (lf 2885787659) (lf 2885787659)) (node (lf 31339772796967) (lf 131953073193006) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 93467615510536) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9298289549712696230074)) (node (node (lf 5570453523) (lf 1008913531129298998) (lf 5570453523) (lf 5570453523)) (node (lf 68723570860085) (lf 891817738707189768) (lf 68723570860085) (lf 68723570860085)) (node (lf 860261) (lf 8560136018197622521894) (lf 860261) (lf 860261)) (lf 2105585)) (node (node (lf 6509830161) (lf 7600815242275805528080) (lf 6509830161) (lf 6509830161)) (node (lf 118211393151111) (lf 12819333180) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930605) (lf 13154058308) (lf 68727060930605) (lf 68727060930605)) (lf 3391797)) (node (node (lf 102815948431499) (lf 6420241649148895789096) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 891820491177246788) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 7748524327043827548220) (lf 16443662547) (lf 16443662547)) (lf 3162467))) (node (node (node (lf 15944059559941) (lf 138551552344092) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653869361651925158) (lf 131953610063926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843421) (lf 8117414143935113560072) (lf 1843421) (lf 1843421)) (lf 139105067245757)) (node (node (lf 1515657) (lf 981890282822516800) (lf 1515657) (lf 1515657)) (node (lf 139100906021037) (lf 860288693293219852) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047274535) (lf 115460130095146) (lf 7047274535) (lf 7047274535)) (lf 3178761)) (node (node (lf 1315106070263562244) (lf 131951059927056) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 13893197963) (lf 778328) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 13959364688) (lf 15906676909) (lf 15906676909)) (lf 3473729)) (node (node (lf 59927477723179) (lf 1080956277062271016) (lf 59927477723179) (lf 59927477723179)) (node (lf 1080987069898670224) (lf 1099000917779185732) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16980549875) (lf 9003074065242245660740) (lf 16980549875) (lf 16980549875)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3228021) (lf 155653) (lf 155653)) (node (lf 59927477723149) (lf 9298023796645367906344) (lf 59927477723149) (lf 59927477723149)) (node (lf 12470512451469747699730) (lf 1004418178912763974) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2007269)) (node (node (lf 9887652997285959254020) (lf 864783498371137576) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737953558581) (lf 138550948364346) (lf 35737953558581) (lf 35737953558581)) (node (lf 794719) (lf 9003056017858387312648) (lf 794719) (lf 794719)) (lf 141304224653501)) (node (node (lf 1946378251) (lf 13826023502) (lf 1946378251) (lf 1946378251)) (node (lf 1135012671898730668) (lf 1004411577950584844) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16577798375) (lf 134151828045866) (lf 16577798375) (lf 16577798375)) (lf 3178765)) (node (node (lf 100617059377319) (lf 9298167898639304491024) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027415749) (lf 15570821224) (lf 14027415749) (lf 14027415749)) (node (lf 7584211047) (lf 14093582418) (lf 7584211047) (lf 7584211047)) (lf 3195205))) (node (node (node (lf 565253) (lf 3506559) (lf 565253) (lf 565253)) (node (lf 11142328850567594819598) (lf 6863008545114027376684) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 945870283775557712) (lf 48934106587207) (lf 48934106587207)) (lf 16577896633)) (node (node (lf 11745222795) (lf 1008900885470511148) (lf 11745222795) (lf 11745222795)) (node (lf 33539064422427) (lf 131956025983066) (lf 33539064422427) (lf 33539064422427)) (node (lf 1153045214564843680) (lf 7305739392490930634764) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 115457138689183988937637950)) (node (node (lf 10478164998020038606860) (lf 1080977171206242382) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11806492703664705568800) (lf 1004413778718703654) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132506789404841) (lf 127555295051826) (lf 132506789404841) (lf 132506789404841)) (lf 3359007)) (node (node (lf 57728185999399) (lf 105557411659804) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906611397) (lf 122607492595762) (lf 15906611397) (lf 15906611397)) (node (lf 111225898279995991999184976) (lf 7674674294856513683506) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3408207))) (node (node (node (lf 1122313) (lf 927831143100301328) (lf 1122313) (lf 1122313)) (node (lf 133053122240674) (lf 8265123224305089069100) (lf 133053122240674) (lf 133053122240674)) (node (lf 67626206978123) (lf 129757338239064) (lf 67626206978123) (lf 67626206978123)) (lf 8255332411)) (node (node (lf 88520417976457) (lf 138551552344116) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224227824150620029098) (lf 1004393985495842824) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 114360350015526) (lf 1892515) (lf 1892515)) (lf 2105473)) (node (node (lf 1237135) (lf 1135039058432458864) (lf 1237135) (lf 1237135)) (node (lf 178127595151426) (lf 936853737262678058) (lf 178127595151426) (lf 178127595151426)) (node (lf 15906726091) (lf 114361826410556) (lf 15906726091) (lf 15906726091)) (lf 3162411)) (node (node (lf 127555698237576) (lf 14630469660) (lf 127555698237576) (lf 127555698237576)) (node (lf 100948774286038799349235726) (lf 1004410481660166204) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1153054011731804368) (lf 9002902921859335503928) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3490139))) (node (node (node (lf 10403029131) (lf 1335324) (lf 10403029131) (lf 10403029131)) (node (lf 65424633258023) (lf 1135009369000722484) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555816989) (lf 108860778528776) (lf 53332555816989) (lf 53332555816989)) (lf 70926889558109)) (node (node (lf 1237127) (lf 927843788759089210) (lf 1237127) (lf 1237127)) (node (lf 35738221977629) (lf 122604674023432) (lf 35738221977629) (lf 35738221977629)) (node (lf 958565) (lf 9002893904764476096550) (lf 958565) (lf 958565)) (lf 17248821441)) (node (node (lf 12953329809) (lf 95667175669776) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 14966882372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314358828) (lf 114362497499206) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3178809)) (node (node (lf 129205167022219) (lf 94569274638376) (lf 129205167022219) (lf 129205167022219)) (node (lf 62128917192721) (lf 936856487451033668) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315699) (lf 8707809062073997606972) (lf 16846315699) (lf 16846315699)) (lf 3309929)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 130303739125901) (lf 131952670539816) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309248211) (lf 1062972120894373958) (lf 16309248211) (lf 16309248211)) (lf 7986896951)) (node (node (lf 11610988683) (lf 1008898686447255592) (lf 11610988683) (lf 11610988683)) (node (lf 1405154423445291048) (lf 131954281152576) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1843423) (lf 97865930522636) (lf 1843423) (lf 1843423)) (lf 139104127525053)) (node (node (lf 6107389979) (lf 15033720928) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 936853735249412108) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 7748461266753439596586) (lf 16040911015) (lf 16040911015)) (lf 3326221)) (node (node (lf 100617059360903) (lf 11274616860) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832722117) (lf 15838576735) (lf 14832722117) (lf 14832722117)) (node (lf 16175194347) (lf 15570108504) (lf 16175194347) (lf 16175194347)) (lf 3342661))) (node (node (node (lf 4764803079) (lf 113260637044803) (lf 4764803079) (lf 4764803079)) (node (lf 855780147877691534) (lf 102266124582956) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106488855) (lf 990906280049344592) (lf 48934106488855) (lf 48934106488855)) (lf 16443580601)) (node (node (lf 13892968591) (lf 13087653934) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550665754) (lf 138554572243056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 8707709956493916209164) (lf 876647) (lf 876647)) (lf 2105567)) (node (node (lf 221199) (lf 1008923977362178134) (lf 221199) (lf 221199)) (node (lf 1153027620231151776) (lf 1044957720237375526) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638241449) (lf 107764488110136) (lf 15638241449) (lf 15638241449)) (lf 3522847)) (node (node (lf 7046766601) (lf 123151745187868) (lf 7046766601) (lf 7046766601)) (node (lf 1062970472298791108) (lf 1062972119552196658) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 13577380161132323209296) (lf 7231970451485188653106) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3211601))) (node (node (node (lf 1188972292932182020) (lf 1008895936393117712) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 4094074931) (lf 11677368366) (lf 4094074931) (lf 4094074931)) (node (lf 104576584825608357357895706) (lf 1099008066416705644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16980599003)) (node (node (lf 7674566190327676371080) (lf 13087719478) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1548349) (lf 860285394489851912) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 129753513033766) (lf 1990819) (lf 1990819)) (lf 8657969249)) (node (node (lf 1826959) (lf 981863889643995152) (lf 1826959) (lf 1826959)) (node (lf 1459221259480481796) (lf 1004423674591936554) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 127555966140476) (lf 16846250187) (lf 16846250187)) (lf 3391789)) (node (node (lf 58827026571307) (lf 981902372551442460) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912858267791) (lf 1004413780195098684) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852679251) (lf 7305793462074738245692) (lf 7852679251) (lf 7852679251)) (lf 3318163))) (node (node (node (lf 13624270987) (lf 117660831105052) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 14362001460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567320846287716380) (lf 120955406614536) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 68726792364093)) (node (node (lf 14429642887) (lf 1008913531397734458) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 1098983321566609416) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241477) (lf 9003056034351061729318) (lf 15638241477) (lf 15638241477)) (lf 3219847)) (node (node (lf 1400995) (lf 100065222246416) (lf 1400995) (lf 1400995)) (node (lf 12175328519692063694914) (lf 14966931530) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15906726061) (lf 134153707094086) (lf 15906726061) (lf 15906726061)) (lf 3440955)) (node (node (lf 8633913990596238000266) (lf 8855211866882985787432) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16174948559) (lf 1004418178778546244) (lf 16174948559) (lf 16174948559)) (node (lf 68727329415221) (lf 8707908141265799938108) (lf 68727329415221) (lf 68727329415221)) (lf 3244397)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 129753983303820) (lf 8855446054063609479208) (lf 129753983303820) (lf 129753983303820)) (node (lf 16443400389) (lf 1004417079669555274) (lf 16443400389) (lf 16443400389)) (lf 2023639)) (node (node (lf 3154255887) (lf 94568939159596) (lf 3154255887) (lf 3154255887)) (node (lf 12416639145) (lf 119860592590926) (lf 12416639145) (lf 12416639145)) (node (lf 1843297) (lf 108861046964236) (lf 1843297) (lf 1843297)) (lf 9445872513899808129212)) (node (node (lf 119859250946186) (lf 16912769148) (lf 119859250946186) (lf 119859250946186)) (node (lf 1564859) (lf 990868890211549196) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 9002956957358282653738) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490065)) (node (node (lf 8486285992611741450374) (lf 11543085084) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832722061) (lf 16376389748) (lf 14832722061) (lf 14832722061)) (node (lf 16040943823) (lf 129757136912476) (lf 16040943823) (lf 16040943823)) (lf 3293511))) (node (node (node (lf 11208302727) (lf 774708755769425936) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 113261241024556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951382) (lf 122609640079442) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140753999134904)) (node (node (lf 44531361882121) (lf 1335348) (lf 44531361882121) (lf 44531361882121)) (node (lf 138001394393267) (lf 9298239990318203011150) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 9002956940865608237068) (lf 1892581) (lf 1892581)) (lf 2056415)) (node (node (lf 1319063) (lf 1008926176385433690) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 14966669354) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 12348751928) (lf 7449976939) (lf 7449976939)) (lf 3260709)) (node (node (lf 128105521160359) (lf 864793387331960860) (lf 128105521160359) (lf 128105521160359)) (node (lf 1062970471896088716) (lf 1004413779926663224) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 132507192074449) (lf 9002956961756329164850) (lf 132507192074449) (lf 132507192074449)) (lf 3227987))) (node (node (node (lf 11342585993) (lf 92369915805724) (lf 11342585993) (lf 11342585993)) (node (lf 7852236853) (lf 117659421818926) (lf 7852236853) (lf 7852236853)) (node (lf 138003407790235) (lf 6936723444023752441864) (lf 138003407790235) (lf 138003407790235)) (lf 16846250203)) (node (node (lf 936836693155217544) (lf 981884785264377910) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 68723839311931) (lf 860290892048072712) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 7231970444888118886438) (lf 7315726437) (lf 7315726437)) (lf 17249050865)) (node (node (lf 4362346525) (lf 6346436645261274316816) (lf 4362346525) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 14966734898) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 111063828348996) (lf 1941613) (lf 1941613)) (lf 3506479)) (node (node (lf 102816082665643) (lf 1080987063388209180) (lf 102816082665643) (lf 102816082665643)) (node (lf 8191291231262545068174) (lf 1004423675799896124) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7718199347) (lf 8560172059089269456956) (lf 7718199347) (lf 7718199347)) (lf 3490145))) (node (node (node (lf 7453250302387237781643) (lf 123158389325852) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100617327796375) (lf 16912449588) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810651) (lf 6789203534629336137736) (lf 1810651) (lf 1810651)) (lf 114852565098911132447113276)) (node (node (lf 12416376969) (lf 12886237248) (lf 12416376969) (lf 12416376969)) (node (lf 68723570745373) (lf 12818939916) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449944167) (lf 108863060230186) (lf 7449944167) (lf 7449944167)) (lf 3318163)) (node (node (lf 6778429481) (lf 113259361976336) (lf 6778429481) (lf 6778429481)) (node (lf 99740291233317385788735498) (lf 14966980688) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091565) (lf 129755928952906) (lf 139104396091565) (lf 139104396091565)) (lf 3375425)) (node (node (lf 3020251149) (lf 11274715176) (lf 3020251149) (lf 3020251149)) (node (lf 15101206673) (lf 1062957271447494724) (lf 15101206673) (lf 15101206673)) (node (lf 1675403390463279156) (lf 7748542345840383574084) (lf 1675403390463279156) (lf 1675403390463279156)) (lf 3375473)))) (node (node (node (node (lf 73733) (lf 3539325) (lf 73733) (lf 73733)) (node (lf 25841409253391) (lf 864785690750517292) (lf 25841409253391) (lf 25841409253391)) (node (lf 2007261) (lf 122609103208522) (lf 2007261) (lf 2007261)) (lf 16577781975)) (node (node (lf 9731956875) (lf 11544059948) (lf 9731956875) (lf 9731956875)) (node (lf 1581241) (lf 119861129461846) (lf 1581241) (lf 1581241)) (node (lf 1153045214564942032) (lf 127552744914956) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 1056879)) (node (node (lf 10478020867438799962124) (lf 981897979403911246) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11806208975238779568160) (lf 14966636582) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1621353597059760168) (lf 107764085456946) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3391773)) (node (node (lf 3825541159) (lf 95661001654300) (lf 3825541159) (lf 3825541159)) (node (lf 14027366541) (lf 1004410480989077554) (lf 14027366541) (lf 14027366541)) (node (lf 16040714415) (lf 134156257230956) (lf 16040714415) (lf 16040714415)) (lf 3260747))) (node (node (node (lf 11208417415) (lf 837759150552727568) (lf 11208417415) (lf 11208417415)) (node (lf 11289920813158069854226) (lf 131952938975276) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 189122443157590) (lf 1098993765584617535) (lf 189122443157590) (lf 189122443157590)) (lf 2056315)) (node (node (lf 10035389081661512712200) (lf 117660831105076) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 102816351084699) (lf 9298239996915272777818) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 97867675353126) (lf 1876131) (lf 1876131)) (lf 2023615)) (node (node (lf 1269911) (lf 1080987066810892384) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 1004410480452206634) (lf 1630403) (lf 1630403)) (node (lf 8255266891) (lf 134152767569976) (lf 8255266891) (lf 8255266891)) (lf 3227943)) (node (node (lf 127555698237606) (lf 981890277923356700) (lf 127555698237606) (lf 127555698237606)) (node (lf 61028331806795) (lf 1062972119954849848) (lf 61028331806795) (lf 61028331806795)) (node (lf 141303419314385) (lf 7305793459875714990136) (lf 141303419314385) (lf 141303419314385)) (lf 3277145))) (node (node (node (lf 5033271307) (lf 100066497314844) (lf 5033271307) (lf 5033271307)) (node (lf 31339772698647) (lf 138550143057966) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029609626) (lf 97865662087176) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2072701)) (node (node (lf 10109185075051814371347) (lf 1080963977066709046) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 33539064438813) (lf 909832137216704520) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 8707709970787567370278) (lf 7852630117) (lf 7852630117)) (lf 2105569)) (node (node (lf 6510092321) (lf 8264898028930557345808) (lf 6510092321) (lf 6510092321)) (node (lf 1035945575865442498) (lf 12617244732) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314408036) (lf 120959433146436) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424565)) (node (node (lf 129205167038635) (lf 774711498374479912) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 1004411581708681284) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 8560181066288524214332) (lf 16443662515) (lf 16443662515)) (lf 3228003))) (node (node (node (lf 24740957921293) (lf 774711505823563816) (lf 24740957921293) (lf 24740957921293)) (node (lf 9076653869361651925142) (lf 138550679928886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980386013) (lf 8560136001704948105224) (lf 16980386013) (lf 16980386013)) (lf 139105067180253)) (node (node (lf 12416458889) (lf 1008911880586788928) (lf 12416458889) (lf 12416458889)) (node (lf 139101174472877) (lf 882810539720867852) (lf 139101174472877) (lf 139101174472877)) (node (lf 7986798663) (lf 11409227818) (lf 7986798663) (lf 7986798663)) (lf 3211529)) (node (node (lf 1315106070263595012) (lf 138548129792016) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 15772377291) (lf 1826904) (lf 15772377291) (lf 15772377291)) (node (lf 16980484269) (lf 120960238452816) (lf 16980484269) (lf 16980484269)) (lf 3506497)) (node (node (lf 59926403964941) (lf 100066832859176) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 909835989198389318) (lf 1728595) (lf 1728595)) (node (lf 2007283) (lf 9002920943954426413126) (lf 2007283) (lf 2007283)) (lf 3506545))))) (node (node (node (node (node (lf 548869) (lf 3277173) (lf 548869) (lf 548869)) (node (lf 11068532865973856059404) (lf 113260972589096) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12470512453668770955282) (lf 122608834773062) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16980549861)) (node (node (lf 9887652997286160605188) (lf 11275624488) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 31339772813353) (lf 113262583201856) (lf 31339772813353) (lf 31339772813353)) (node (lf 778331) (lf 93467883945996) (lf 778331) (lf 778331)) (lf 141304224522429)) (node (node (lf 3959660571) (lf 14362894422) (lf 3959660571) (lf 3959660571)) (node (lf 138551150198956) (lf 909832137485139980) (lf 138551150198956) (lf 138551150198956)) (node (lf 15638257863) (lf 6936777505910978658346) (lf 15638257863) (lf 15638257863)) (lf 3195149)) (node (node (lf 96218610196615) (lf 9298239956233342550032) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832771275) (lf 15571083368) (lf 14832771275) (lf 14832771275)) (node (lf 7584211023) (lf 127557442535506) (lf 7584211023) (lf 7584211023)) (lf 3227973))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 96218744414351) (lf 7084369473998944649260) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426915254355) (lf 945870277333106768) (lf 65426915254355) (lf 65426915254355)) (lf 16577798329)) (node (node (lf 13892706443) (lf 1080958479508570156) (lf 13892706443) (lf 13892706443)) (node (lf 67624059232299) (lf 138553095848026) (lf 67624059232299) (lf 67624059232299)) (node (lf 843877) (lf 7748461250260765179916) (lf 843877) (lf 843877)) (lf 2105595)) (node (node (lf 10478164998020239958028) (lf 1135020366734786638) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 141300197728441) (lf 1004417077253636134) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257833) (lf 129754318340146) (lf 15638257833) (lf 15638257833)) (lf 3408159)) (node (node (lf 57727112241161) (lf 426012) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832672909) (lf 990889780932476978) (lf 14832672909) (lf 14832672909)) (node (lf 13577380161132323242088) (lf 7748461271151486107698) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3457359))) (node (node (node (lf 1188959098322862084) (lf 963859940119330832) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 133053390676130) (lf 8855419034664868462636) (lf 133053390676130) (lf 133053390676130)) (node (lf 51133398212635) (lf 134155384815704) (lf 51133398212635) (lf 51133398212635)) (lf 8255135803)) (node (node (lf 114908697043081) (lf 878304194132918326) (lf 114908697043081) (lf 114908697043081)) (node (lf 9224227824150620029082) (lf 860280996443275272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 11140792358) (lf 1990891) (lf 1990891)) (lf 8658067569)) (node (node (lf 1564823) (lf 79168327090192) (lf 1564823) (lf 1564823)) (node (lf 178125514752004) (lf 1004418177033715754) (lf 178125514752004) (lf 178125514752004)) (node (lf 15906726059) (lf 115461338054716) (lf 15906726059) (lf 15906726059)) (lf 3244331)) (node (node (lf 1400875) (lf 15033171996) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 891816085010505788) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011597586640) (lf 7748542339243313807416) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3178845))) (node (node (node (lf 11476770955) (lf 1597468) (lf 11476770955) (lf 11476770955)) (node (lf 65424633258007) (lf 12885426228) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725718605853) (lf 114358336749576) (lf 68725718605853) (lf 68725718605853)) (lf 68727329366109)) (node (node (lf 1499287) (lf 963877535123947578) (lf 1499287) (lf 1499287)) (node (lf 68723839311925) (lf 1004423672310235144) (lf 68723839311925) (lf 68723839311925)) (node (lf 827461) (lf 8707773021182350671910) (lf 827461) (lf 827461)) (lf 3162371)) (node (node (lf 15100813457) (lf 9664102416) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 13289119814) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 13288276038) (lf 139104396091627) (lf 139104396091627)) (lf 3326265)) (node (node (lf 6862972516324592599178) (lf 7600833269868454576168) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1513262256791076880) (lf 1004417079266902084) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16309182643) (lf 8560280145480326545468) (lf 16309182643) (lf 16309182643)) (lf 3342697)))) (node (node (node (node (lf 9518817189505810874372) (lf 3449251) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 130304812884109) (lf 138549740404776) (lf 130304812884109) (lf 130304812884109)) (node (lf 1089990970954113218) (lf 1099000917913403462) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 7986667575)) (node (node (lf 11611021453) (lf 1008913530189774888) (lf 11611021453) (lf 11611021453)) (node (lf 12953526455) (lf 138551351017536) (lf 12953526455) (lf 12953526455)) (node (lf 1827035) (lf 101164465455116) (lf 1827035) (lf 1827035)) (lf 9445872513900345131228)) (node (node (lf 12550627467) (lf 15033983072) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 936825694683004940) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 8117414162626811232298) (lf 16577781959) (lf 16577781959)) (lf 3375377)) (node (node (lf 127005875364007) (lf 1008898681950502940) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906463941) (lf 15839518828) (lf 15906463941) (lf 15906463941)) (node (lf 16175194343) (lf 15838576728) (lf 16175194343) (lf 16175194343)) (lf 3162439))) (node (node (node (lf 4765048839) (lf 131952334995523) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260774) (lf 9297996777246626889772) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164807) (lf 1062972121565462608) (lf 135804116164807) (lf 135804116164807)) (lf 17248886969)) (node (node (lf 7600842263877932630150) (lf 1008913530592428078) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124558541550600218) (lf 8265105228598277226574) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 7305793435686459179020) (lf 942183) (lf 942183)) (lf 2105535)) (node (node (lf 188431) (lf 1080981571400237142) (lf 188431) (lf 188431)) (node (lf 1153027620231119008) (lf 1062972118746890278) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175145129) (lf 108863999754296) (lf 16175145129) (lf 16175145129)) (lf 3178789)) (node (node (lf 57728185999369) (lf 131948911951900) (lf 57728185999369) (lf 57728185999369)) (node (lf 990906280788394124) (lf 1098983324385181746) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 13577380161132188991568) (lf 8117414167024857743410) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3244369))) (node (node (node (lf 9731907719) (lf 1008913528579162128) (lf 9731907719) (lf 9731907719)) (node (lf 7852171315) (lf 100067235512366) (lf 7852171315) (lf 7852171315)) (node (lf 121510733373595) (lf 76974940848136) (lf 121510733373595) (lf 121510733373595)) (lf 16980598971)) (node (node (lf 936828446616682632) (lf 927841589735833654) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35738222026805) (lf 1004400582565707784) (lf 35738222026805) (lf 35738222026805)) (node (lf 1597603) (lf 134151559610406) (lf 1597603) (lf 1597603)) (lf 8657969217)) (node (node (lf 8191210140627507527822) (lf 1008885487810871312) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1876165) (lf 1062972119015325738) (lf 1876165) (lf 1876165)) (node (lf 16846250155) (lf 129754989428796) (lf 16846250155) (lf 16846250155)) (lf 3359023)) (node (node (lf 58827831894059) (lf 1008926169741606940) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717255) (lf 1004418178241675324) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 7674728343549600366652) (lf 7852679219) (lf 7852679219)) (lf 3375457))) (node (node (node (lf 11476885643) (lf 119857706909724) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957927) (lf 14630469684) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305051) (lf 127552476479496) (lf 15101305051) (lf 15101305051)) (lf 114852675792889672658419772)) (node (node (lf 14429905047) (lf 1080966176089964602) (lf 14429905047) (lf 14429905047)) (node (lf 33538661785629) (lf 1099000913752653832) (lf 33538661785629) (lf 33538661785629)) (node (lf 16443613413) (lf 101166478721066) (lf 16443613413) (lf 16443613413)) (lf 3260675)) (node (node (lf 1466531) (lf 105562780467216) (lf 1466531) (lf 1466531)) (node (lf 12175256455500754599946) (lf 13959299135) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091621) (lf 114362765934666) (lf 139104396091621) (lf 139104396091621)) (lf 3473723)) (node (node (lf 8633913991695749628042) (lf 9297933724652820332584) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448465) (lf 122608700555332) (lf 14027448465) (lf 14027448465)) (node (lf 68727329300533) (lf 7453376426261984362564) (lf 68727329300533) (lf 68727329300533)) (lf 3260781)))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674252) (lf 95669054717996) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728709) (lf 945866978798223434) (lf 1728709) (lf 1728709)) (lf 2023607)) (node (node (lf 5301739535) (lf 819749701120606252) (lf 5301739535) (lf 5301739535)) (node (lf 1515703) (lf 123159127523406) (lf 1515703) (lf 1515703)) (node (lf 53332555800657) (lf 114358605185036) (lf 53332555800657) (lf 53332555800657)) (lf 9335178535360133824700)) (node (node (lf 33537051025421) (lf 16912449603) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564855) (lf 1062926485121916940) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 8707854088174666743850) (lf 1908841) (lf 1908841)) (lf 3522833)) (node (node (lf 8486322021408760414342) (lf 981879282806915100) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15906463885) (lf 860290894866645042) (lf 15906463885) (lf 15906463885)) (node (lf 16040943791) (lf 134155183489116) (lf 16040943791) (lf 16040943791)) (lf 3342663))) (node (node (node (lf 13355786375) (lf 89619861766160) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 117659287601196) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 990907373118521426) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 135256306679992)) (node (node (lf 10035389073414974177288) (lf 548916) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103916399583387) (lf 8265123247394833252438) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 93469628776486) (lf 1925349) (lf 1925349)) (lf 2056383)) (node (node (lf 1319055) (lf 1080983768276009050) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 860285396771553322) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 120958627840056) (lf 7315742795) (lf 7315742795)) (lf 3309861)) (node (node (lf 128104447402121) (lf 12482723868) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472298741900) (lf 936853738202202168) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 141303419347177) (lf 9003001997752602951730) (lf 141303419347177) (lf 141303419347177)) (lf 3277139))) (node (node (node (lf 92368641532038) (lf 94568939094044) (lf 92368641532038) (lf 92368641532038)) (node (lf 11363716799950966136882) (lf 119858445107246) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9224371956933029675210) (lf 7674593206973476683784) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16846250171)) (node (node (lf 5570224147) (lf 981891933365026870) (lf 5570224147) (lf 5570224147)) (node (lf 33539064504365) (lf 882810539452432392) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852597349) (lf 7453331373773036159014) (lf 7852597349) (lf 7852597349)) (lf 17249050849)) (node (node (lf 6509830173) (lf 756683905725431824) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 12819300408) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930667) (lf 114362363281476) (lf 68727060930667) (lf 68727060930667)) (lf 3522863)) (node (node (lf 96218878664843) (lf 1135030259721961500) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297806) (lf 1044940129527726140) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577896691) (lf 8707746011679214305340) (lf 16577896691) (lf 16577896691)) (lf 3514795))) (node (node (node (lf 1155085) (lf 131952334995484) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 1008926169741606964) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353243) (lf 9002812823478508863496) (lf 16980353243) (lf 16980353243)) (lf 114852675792886373586534460)) (node (node (lf 1319049) (lf 13087801408) (lf 1319049) (lf 1319049)) (node (lf 106115557187757) (lf 9396019212) (lf 106115557187757) (lf 106115557187757)) (node (lf 7986815079) (lf 111062083518506) (lf 7986815079) (lf 7986815079)) (lf 3326211)) (node (node (lf 1315106070263595048) (lf 119856431841296) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 14698537163) (lf 14966997074) (lf 14698537163) (lf 14698537163)) (node (lf 16175177901) (lf 134153975529546) (lf 16175177901) (lf 16175177901)) (lf 3408193)) (node (node (lf 7315234859) (lf 927833887449972776) (lf 7315234859) (lf 7315234859)) (node (lf 16174948497) (lf 1062972120760156228) (lf 16174948497) (lf 16174948497)) (node (lf 13724936101522781798452) (lf 9002956971651933814852) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3408241)))) (node (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810471) (lf 11543150636) (lf 61026049810471) (lf 61026049810471)) (node (lf 2007237) (lf 990902975072010314) (lf 2007237) (lf 2007237)) (lf 16577781943)) (node (node (lf 9731956871) (lf 13087637548) (lf 9731956871) (lf 9731956871)) (node (lf 1515689) (lf 123159664394326) (lf 1515689) (lf 1515689)) (node (lf 1013431976714698912) (lf 129751768203276) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1007727)) (node (node (lf 10478164982626875817996) (lf 981897981551394894) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11806492703664705601592) (lf 1004400584578973734) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1621357445551800360) (lf 111062620389426) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3473693)) (node (node (lf 2751782921) (lf 11677319196) (lf 2751782921) (lf 2751782921)) (node (lf 15906611409) (lf 1004411580500721714) (lf 15906611409) (lf 15906611409)) (node (lf 8855513644349823500462) (lf 6936804531906789441586) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293515))) (node (node (node (lf 13355901063) (lf 864780748316999696) (lf 13355901063) (lf 13355901063)) (node (lf 133603213631667) (lf 138550008840236) (lf 133603213631667) (lf 133603213631667)) (node (lf 23086178390) (lf 1099000918718709842) (lf 23086178390) (lf 23086178390)) (lf 8389615707)) (node (node (lf 79724190736521) (lf 123158389325876) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001260109995) (lf 9298240000213807661152) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 101166210285606) (lf 1925351) (lf 1925351)) (lf 1958111)) (node (node (lf 1269903) (lf 1080987068958376032) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 891817740988891178) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 107764756545596) (lf 7181262891) (lf 7181262891)) (lf 3309863)) (node (node (lf 127554691580040) (lf 1008911876090232860) (lf 127554691580040) (lf 127554691580040)) (node (lf 44535523139599) (lf 1098983324787834936) (lf 44535523139599) (lf 44535523139599)) (node (lf 1153054011731837160) (lf 7674728341350577111096) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3293529))) (node (node (node (lf 2885902347) (lf 107214597963804) (lf 2885902347) (lf 2885902347)) (node (lf 65424767508519) (lf 8265123225404600696878) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956382669815962) (lf 101164197019656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 68727732084829)) (node (node (lf 1237015) (lf 1135007172595253302) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 936853734980976648) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693637) (lf 9002857875967457067046) (lf 7315693637) (lf 7315693637)) (lf 2105537)) (node (node (lf 1319057) (lf 8855193839290336739344) (lf 1319057) (lf 1319057)) (node (lf 963883583311200390) (lf 14966816828) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429734148749317144620) (lf 127556503011396) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3359031)) (node (node (lf 129204227498123) (lf 6715389554328785485864) (lf 129204227498123) (lf 129204227498123)) (node (lf 62128917192783) (lf 909834889686761540) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 9002902924058358759484) (lf 16577880275) (lf 16577880275)) (lf 3309923))) (node (node (node (lf 9887580933094851559428) (lf 92369915904040) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651826838) (lf 105565599039546) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980386013) (lf 8707709954294892953608) (lf 16980386013) (lf 16980386013)) (lf 139105067180221)) (node (node (lf 101165808402568) (lf 1080969474624847936) (lf 101165808402568) (lf 101165808402568)) (node (lf 105565801365676) (lf 882782499154460684) (lf 105565801365676) (lf 105565801365676)) (node (lf 7986798631) (lf 120957688315946) (lf 7986798631) (lf 7986798631)) (lf 3227913)) (node (node (lf 1368103) (lf 9298086833846011674640) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 14765514844) (lf 14698504331) (lf 14698504331)) (node (lf 9298240007368016167084) (lf 127557308317776) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3522881)) (node (node (lf 4094009357) (lf 102265856147496) (lf 4094009357) (lf 4094009357)) (node (lf 63228026216531) (lf 1004413780866187334) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549875) (lf 9002956972751445442630) (lf 16980549875) (lf 16980549875)) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p25719 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf4e24983d287b3124c1ec427b862e09ea13fc31704fd0a0618b828085970c5416542c5862a0b12161c3150585065e0b58196832705ac0c9419982d606620f6c16d03d909060b78240848b05bc1224f0b8682103a0c8c16b03210d8e19e83628873124421c4437892210da21ac491086909e618b827884fb0c5c13e424382de090a123c16f048d07be0b681ee86c30cf41b0435d867a0d721afc33d06bd10c6248843088671244219432986260ca2250c48d094138562c88e1488bf123c22f445b891e116a22cc48f08b11176247845c893f123424f449d891a1272251c48d09450d9619e83649deb0a5c7854ee582da3b92267c4cf1de939462488e509d1305bc7444e61862e398278cc5930b893c5e0698039032908c60c881970a1a08c2393c72702611d0e40787428ec3203c3b04f158b2616fa789c15f01a53c462fa834b0f162022787c16106590d96020851306c93c3605480a500310d2e199834a9e170c5c30b80e704f93c2618c80a11c893c1e0aa82d31e0b041c0904f03822202740a74f0182ae1f6409087238f021c8a751c64f0589047e751811e8937121424d4eff8b1e16342684efd862e039c13c4efb8d521ac43474ef98daa3a2c77884d09def0cfc2a884d09deb130c00a8196858f0c54163474b8ee61d2a779c035032d3bc6288850d0d853a2e36a8e8a86571b641954eef89f200b428e804b0fcb1f94380c7cd0e013bb60af80fe9dd7039c13f4ee9867a141c1b04e3b82d614240c9474f9c761d3a37cc0950449174e27f85d304ca12cc0c186f90fc10b2618a82c89dcf0c5432782c89dcb154403981ec84670c641194ee3990e32440fd8c9e9dc3136428e4edf845e3b762cd859709a110fe212843e9db7016c0e9434d83fa0d3276cc6b10d4e18e276bc6c70ce13b5607484349da70c542ec85dd059538b619b853f1c5a385a1a4c0230691385e03081d2869b137c29c833300b6008c0e9874506991e2e3e6878a8fbb04cc09e80fe8e8f12fc260865a8e7b144c70b47138db21a52070c3e502b61b3424285890622025415087cf0fa620843fd87250e9e207c38987f91da2089405c80bb0b5616b40e384fb0056016c00d853909aa074c3a487470f9a203437987dd0e7a003c259818301c2183409886a5020218f41644ed18b120c4404a82228fef205c40c87f69d9f16242ad85aa86431b2c1904ecd890a1b341f284989d9705941964ec986660d2626f83489d8f137400e8e7a9d8b38e43974ec39d521b4c3614ec1867a124c2488364894b1b9425247598c4e18bc36141d180c2074206ac8110eb1033e06a8137019d12962468169094937ee27284e11bf53afe0cf8cc284d70c3c1354ebd803e0d240238ebb8dfa1e12749c30b1d253ae600f83489d6f1dd475ac8210e9d3ace3e88eb190321c72757c1611d5b03a407f4eab8d9a12142c383c90b5a38ec3d14ea98c9619242684ea7998a067c633419582d6065270bc16b1c2d0cbe18986df05220cba752c313065d3a8e09680b89d4304242264e9f8b1216b274ec589030208921ebc493015a0f5a74dc651081a116a74cc48502ba3a4c24c8e978efa1f563eb87d49d2b0c3c1448e9382ba0c92748c0e702c20a3c07f4e8f8c8e04341564e8d862a195c745c58d0d853a262f382449cdb12cc73685629d0f136c0bd4e858a0200bc1ab4e8382f20124740c7310dfb204c37e4e7f818e015a73ec5930b8539ee12a820102f91bb6016804a8c771e1401686ed0dfa012a31bc63b0d5218da73cc7ed0e6539de0d681789ceb199c2b14e73803602d40404e718dd21e0a737c4b31cdb1fa440887da9cd70084101817c9cd314dc2af4e67856e053a732c3490ac6398e3c387ed901a1fb272fc0c501211d1672f87448de31bc440385f69cc31884077827c9cb3019472c47998f32397e40887829cbb1e64408872e9cb7008c0fa84e702f139660318e5781ee03c40a74e558b6e16c43614e538bca19641234e518c4203bc21a4e4f810a1e6440887049c9b188c31486c29c970fb4724c5910b85391e09b813504661ae413f4e458b2608ca721c0670121159624684a48ac3159425485609c8303e42e3c0f3029d17062e086ab0b8d38fe29b856287af16741eb4e31863208c234cc4930b3a0f6a34bc6970d4e1a62706c16f1c19001e00380031c611d0624983d68df31be43a047958f9a1e5271ec6a50b5a207c71dc8210fe91e3e40887988dd31ba43c74e3990221d123c8c7910f3538be29c8e2e9c6f03a40a747678df21d9a3dbc6f10f6d38d6003800109f20d52719c51d0fc71bb43f144af8a3a12bc2f847918dda1e42718c53706e138be3f485629c5b0dc437a87488f3f1e6440887e8845b0c6411646f58dea1e7a39dc8110e751d9639d88110ec938ae40687469c5313ec28e4e27817a38963e98e238ff61c4a710c0ed0031387e07580189c3b039400c432d86260cb270dc095017538662e184e90b89385e02081969c2b123c1f6837707ad384e3b4882110290c8e185832280a3014400c4e11990e080c6814e0f84063282706c5dd048938260b58015098606626ddc16b098208fc0cc4db19c1236ec12982491b6138261288e089c0f09447034e0b849e346a6ddcdbb1c1309541268daa9c0f095469e4dbb9b3e093c6dd4e05807200f40a7434786660d1a102c20503f6321a701c15d0641) (q (ReplayFast.packedGroup 6 0x1b1c0a9855b00fa3a82803c6a70d561174802c13f0e81400e40e8122a00311d47ae4fff8e421dc27fec4690e39075e0eb8e309ff704fc22e46f587920f1c27c86f506e53fe6289804106c53fde0c08287197d3fd620483629fe7042c1564ff183aa3cce0568f329fdf14747f6c7e30f093f1618a8fc49fd73b3c00c4fe9827e034a7f3c5510e813d8e3268f629fcb1dcc084863f026210a42254f4d82ba3d32641c09d01a1315e64181a118ad3f8e3e187d09fc30c8c0918fdf8e421df27eec09701713f6e7cc834a9fb3161c04b8ea09faf08046c04fd5831a0062765c6e31d953eae08382e11f553f4e02780188e4b388c39247a58f861e927e8c7f50b553f062c480950f561e8c38b87570fea3f027e7c589012a1f3c3e98eb51c461fe47e0ced11f8202e27e6c70d0fe13f2e0e48cf09f9318643614fc78b160f1a7e2c653058e17862f086c29f87162c1114fc183fa16aa7dfc51d0e531f8c39846f58dea1ca27dec54f03dd3eee32b82c89f7302542c48ea09f6f0bb436583229f0f0b847c34fb5812a02e27d9c4690d9212627d8c6d91e1d3a7e3e987f91c461f3c75a80950b123a7c37c81a701753e3e1768f8e9f5f1acc1644fad820e3eae32082ae9f53151c0f44e37892238da7d3c6cb1f4b0c8c3398fa38fe61dda383c0850a3a1f8c3834f3d9e7a16aa7d0c367078d3e5e03e8f969f3f08b4119859703d93e762738f9b804a0d140bd8f998e721e327cbc095039202e47688f959d6a1c3a70fce1f04fd3e4e04d83c89f23158c02587030fe13e3e0aa84691f053e363718f7688bf196422f4f7782c23dda081c10302413ace0ab83e500fa3b3475987d3025a388c05c4089811200627c5c055019d3e262bb85c09f0f041c2348f009f0b057c0654f8387ca3d327c0c0e704f93d262c38f489eff02547bec3231eae02e27bcc5891ef13dee0ea8e309ef33d6c7a085aa9eef0a64752481d8e462072645c20319153dd60868647055d3dce086844c9ee3057c0684f6f806a06527b6c37708b13c4678884989ed714240ca447f88fe128a7b4c587078d3d9e08484671ecb18fc2264f6386ee11727b0ce790ac53ace0ab8eb29ebf1ff42d64f5d86ee1a76089865908b916be35c84368b5316bc34e85a89eb705547acc6cf06453d5e38a877c9eab02847184f538da20c8a7a8c5790c0e1a3a759cecd1d66048a7a7c0a11e693d3636883231e973a5c24c4f49812e0f1a7a3c0a31c293d163fc85ac9e87023c1db4f418efe1ffa79fc16707ea128a79ecf3709353cee76780569e73126479bc7d50ff93cd62c98e309e6716747184f3182c61282797c1631e553cb62c582249e5711ec2504f2981763a6674c85ac9e4f388c38f4f258f6e1e22791c63f08953c8604b86f69e3f1fdc3394f1d828a03fa788c6730fe61f42781cecd1df3389405d4eeb86961e2c394472b8e961caa76fcd3b19de34b41a68c8e9d9f00c4019814e9d7b1bcc3944eb982c23a92713c3e51c4e3b32755c1310fb53a8605c85ab1d331c5c3ff4e958b220f62745c4e31e2139d604b80ba9ccb164c1174e478bce091a716c67109ba19ca070c31501c1386e0b58ef89c070ccc73244af89ae12ba118c16b0461209e18b8eea904b0c6476f482386663af2410c6c71d9d207e26e8e7490330c2c74c481787be3aaa409c48f1e0520463258e8a901f018471646f986221be2190c30b064120361998eb883a314fc0e848078dc6170a3fdc4871d411f5e09c8e468f9b1b4474a432586160c92111c31104450dd619b83748f8b056470d4499890a12621abc33506ad09b6187826c844b0c441124221862208821b8c33706e11e061858e02863f0c2c18f431d86160c721a2c3330689101619c840486ab0cd41aa44038672100a226c48708990f1e24583c68e331e0438c477f8f021dfa3abc7810ead1c5e3c0871682631f5c09847218fae1c823d4c7d70f511dce3eb87c48e2b1f5c38a400f8ee6003a39cc7730e711c363b9870c8e071dcc38146f38f9a1bca3dfc7cd0f7d1c2e3e6870a8f731f343dc47f98ff61fe23d3c7fb0f4d1d4e3fd87528ebb203c3ae40dd903203723f9c819102d1f0e40c87c28ed720643b5475b90321d6a3a6c8190e991cb6410872c8def208437b47c190421f023d1c8210f451da641087688ebf20843af47e18fe6201a3e5c7f30f951ef63f987bc8f9320343e447af901a1eba384c80d0e111eee40987ba8f5b204c3d644b3902212ca373c8110dcd1ece40887b28d4b209c35247df90461a923edc8250d491cb640f86a489671f6c259472b8fc212ca394c7df096504c639581308e4b1ca409847198e5a04c237bc7250261037638c80dc801f1bdc00746f38de6003a377c6ef001d1bae375800e8dcf1b9c007471d82ae121424c87d110321c747824f1b87060f2c1db4e7b89ba39ea156c30d05590abe18682ae8897121c22543c589160f121e4c48b07910dbe19b836e86e70cdc1b9436d866e0db2203c339080d3a8e18a8ea286570c4c1954ef382d63bca76ac4911da93bde0b68ef69d9b056c7664e938da23a4a70bc53f1c2d103e2f3840e9cd713847354e5382de394a747c30d1d1d3a1619a8e849d37123c74d4e4586323912117c319045d08d618c823487b7124c1ed41e782da079a0f5c16d03d507a60b681e888af123c22b4383867e0e0a1eac49307a9) (ReplayFast.packedGroup 6 0x64c8428ad5002212fc56b81ef06962b1c3c385390fda423256fc0011c6a136c39b878b06962d820d9c1b316c12b365d88736836706cc0008e3509b62b340d6907310192b360d980011c6a136c58d8acd02f2066c56ed08515912b3671a84db1fb518ee71a84db210e2c6c0bc817d03362b348428ae88367000458d831706322d840d99085006a066c0cc84bf219a38d426d908716362e2c566834b1f323a1a0d9c00116c22c6c0f88bc31c6a136c85d834b0f061e3c0d98adb158e07dc574839707462b7456f80610a7e0eec1b841b38f1a1ce458d81f11786000471a84db210e42ec0d6863b1d0e2cfc56681f717b10006012802100022b0c0d98b6095872c6c0f88bc315e607dc86441b3804a2c6c003c3a90722433c86440018366007401080251c6a136c58d800700021e5c39c8177033606ac8428afb07522b5a000cb1b1c6a00748688021004a000485d8ac317b62bf41cb83a317be43945f24ac3963638d400e90d10042000485d83a907360e3c5818b0d21ca2c1a003c1b3163638d400e90d10042009426d8007210a066c0bb87310fc62bd486e90e0800f007401080251c6a2c6c85d8ad715862b6c574839d07222b7c0038adc836700740128249049e06cc56b841f15d906ce58d81b31766107c5df4afb958606cc57d50e587760d52871c05d06e138d68438b84800f0eec00387911c6943865b090df87522e2a86ec4d50a39436e27c851a9f9b02147e68e3ea1b31e441b850d78e921c2c84f50c9963607c45e18b6117162ccc1d490b783ea2bd285ac6672169425e3338e02a113051c09c80fea10f0c5c58d83191c7606d40a3813920eb06dc07f4ebb84a605ea625c01f06963aec0244bf98a8e07ba395c53f0e56385a5ebc7030dd92f2671c81d297870c5418b831903d242dc0f34bb18e021bb25cdd0810e9e1be25cbc025212e05ea59bc4c103252b3618a831321aa2b345cd90d7049a2fe45cb8bc2959b0c54189802521b22b341268249166e421c5e48bb1060207c483a4bb1804a42ec5d84bc9804a42ec3448bb197922ec41a5863b15aa06ce0d99084975f00b45d5d0c906952cde0cd9085166e312c0d68aec966f0c541898b3717ae2e5e3448302966f06b45644acda1aa2ebc5d58b37033606b48428acc966f41dc18a831303e23ea459b81f321122e5a86cd0d5049e2d4a86bc24f1735425e39887e3212d435618a83170481434e02d8080a1a342ec18b831909e613e40cc803515b5433e35b83150d820c5c18c81f1219a12fc2a981990022079a866c315063207c40fb81e9166518ee00e863a97b30c541898e8702f209340f882ff17b1432e2a8807303dd43263c690c78e06012a862c01d049e3a1a861c53f06e1430605a8b70a17f1394127817a9d033a040bc50bd8916026c09847b98f721cda85dc317063242e62898041033142de25f8011033142d6270817d1cf238fa824c05d209202127efcfdf024142ae02e90aaa1673f6c0be50b18b46157a857c03706c542b6030853f06e542ae39b870b010942a618a8317214f179c12150a587e2034a851c5c5074616fa84ec315063242727d4c31506323ea2850c2d314c9427e02d8084934726944d182d51361427603381e6a13713e484cc02d06ad425e27c8ee0a12b175406d8404a12705f4848c5f5211f1f8439a508d862a0c4c2b1865d0605422e2e785f4a1131a2418050878d5e1af43185085862e0c64841c035032142062c485aa9d2b0fc474a507f85ce0c82186c30d0c821cb283ed07d14ce0b54531507d85b60b9c53f507b8d9e3df60ac8f7c92eb41ec4ba8a9707c625e24bac3e507be25d283dc97b15320f845545079934e29d41708a62a0ef009483ac34520e73e640bc507182da05ac11745e18bca1782837c6410ce5075e00c8f0d03ad41b6370816707f2128a835c16707f21b842b24fc781363f1a834c6a90d7216fa194c1610651419e015801f0096419675d8346a0c7044c32c845aa0c31b4c3018634a0bf1b7431a505d813a027c00c447f82c61b5c23f4f579eae0c9282dc1070c820ab282cc6c908c6126282bc6dd1e553f760ad83e11fb9415630780e304d9414e0b2829b8536413a7d6c2f503923eb2828c4690245413e36f8ea4a09b06ac6cc4fff98be06b469c4a4982ae3ffa4cdc203191d265e4cb8a4908ca266a4cbc46308d2265a825cd8f04063262788c63f1e21383e7078d9ca093119c1b950478d4e194c32b8e1909a13f9e0f585951fcd41162ce80ad07b1410e64881f519e140460719010a0830b440e48f74a07f09046d8503d855e40f41914f5383920b44323810d1ea60abc81ec76b0eed40ee03390389fdf3fbc1a550398a8e07aa81bc15d1ea53dce3238f72a06b056476886cf1d6a1dd41924fff820e191c23282af1ffe048a7e8c72d1fa140ce04b815307c23ecc712ce2501713f66366815b1fb109ae071860f02621d8c13550318152063411947258e4a02e2817c409086940b60158182a0271674809502b845a051414050298a9e07b2813c63f0ce540967ff8120a047093c63950218d62394c13e47a78f4e1f4a80fc2391d1d407611c82aca03703a421b4f118d923c4280ccf0d0465405e1a0833f08b1405611c8d1aa02702b411950118c1e09aa807c7cf093140361bf811108b94026804900b9c3a03fa804c0530031401e1bb90069d43))) (q (ReplayFast.packedGroup 6 0x841a690c116d10d3619c853909f20ffc5ba8385070e2d945c18e030696199c3c1834d172a12cc150875b0baa2d521ffc3390922123c2d18bdb14860ffc5234abd957a119455f4b358016434459a4ad3840607d45a740598016434402c81f5166901660108b8709b601643c6834b17510166247800b092615141c1801100b200845c384db0e1a1ce40408179168602c40cd81ab15a603ec5654bb58ae60c22569c05715a52ea6005838f16c9002e00586ad0d762e6620e8630969b0eec8744b47883a2e52007c00f0f092d0e26d8e769643136c0bc4b198f121ef421f4af38922124c016802b15cf30341b28b2e95b7151c0f64ac1891e124c1dd8a94947312c42568bde93a72c8c1b28bdc8ddf0cdc06b80db0ddd002e00586ad0d7618c24e7c49109262cac1b28c06937b06b4376474b8922123c78545198a8e15fa06bc44315b5003e3f1851880172e1c20f84190016035c02d874b188230e46108bf3067214fc26c802306961e0c3c68e390f66273c3ad8ba901b61754202800f0966109401384f31d8230223a5cb87083e106400580d700b61ab435d874b183230745f184d900460d2c3c1878d0f661ce44de84b113a618e472d828303422b9a4e9c41918320ce460e84910926036c202800f084a009c1af8bfe937b1ecc71c833900b6273c3ad8ba101b61754202800f0966109401384f31d822ffa3a5c53f137a2fb422181b30f421e743a587b715b62e743ad89cf854207d476d49bd8a7e1364011834b0f061e3c0d98b768eb7177412340d78922124c59e8b43168e2d245a684d90046110c1a587830f0a1e3c3d987e3036612b42588403084a2d041b28b1903423b82005c41f00ee0ed420c841f170e123c26d80210016035c1058b83137a0d2c3c6873902f206ac0d68b7716da1d6c51c49bd891e2fb45f184431471035e20f841900161ad4356848d0276050c24780d717da2f8c5f98bc50886046c4e786031356274c19682e71379035e01084db0696008426d87830f1a1e3c3d9870d0e722bcc0bc81ab034206b4590805d010a2b045ea8bcf0886035a590cbcd049a2b9a3adc4430eb5035e2f58adb01ae2b9e5928bb51742120e1378e0c81af2b6c02e836f010a0dcc04084b102a6025c20380d701b2120c560c11b0eb72b9c07d8bba8907120c56082570eb61c9a005c02109b6124424981ff21da2f145ea8bd1179e2f34221834b0f061cec3c787b303662b6c25684b11732101c2018e0d0016109412c8bcb06ca300459050ed83e2136c2a384ef091e1a242bf85a116ca2ddc5b68b830696110c3c28a6f0fc605c429050eb89ce2bca59fc5dd167d43a6017850106a9439e1ef8aac8ddf1edc37750e58f323b22727ce4f06e5398e24884931cc51bc637887888e6707f439950df898e3c2a86ec2a1060543462478493219f01cc2a8838287830f0c1e08eaaa19b004404850c98922123c20750c18922123c249835d06be12fc0088382a1770ac417f50b1833e419a7e1c09b1f8542360ab89cd9fb612623ddc491091e118c23489cc887b10f43dd8784a10f0fdc2e250738e121bfa824c6cf0b0e05641f1902d9e8a0c927f0c6cd07ca3b347edcf370b593e96367831e9e8b3d143bd4f9982ba1b4431f846305ce41fc737cfa30ce1103e1a0840e9cc700dc1af4e358d9219da704c6cb0c7e3e9240fc53709be207a628c161053a3a92618c16b037926f6230846308b626f2616c6db0c7130967f6851a834b069428e4c118dba3cfa605c509160d30060d0818297fb12c42034bf985622f96137824097bf1014005835697b739bc8584bd984aa07fc0be4bbf8c9a115a5d9c72902f12ec61dc83e8968b02d40434b3f8562091a58dc05d0a6e0dc2586c53903fa3b6a583c26f032d2c0e27d902c95fb13e428e4afb84de0912579c02502f92bb6010801d18a12ba6792834a95bf00941a34add82aa3f8256dc0db0baa101a56bc5390ac52b1e16a8a1c95871554109455f8a72157a40fc34b1cc6157a3f8c20302f11cce29c881e8367017422183728003000486a8b52800f39e42af40019c6a136c00081b3000e2b0c1ce8391074e1fc419a84f9158e05e439787330e621fb43f18adb15ae304461685371c7e12cc33385d5186210546124adb8366437c56147f183662b0c1c8839d0752001c0008e3509b62c6c85d8c0b18022ff42d185370abe1fc439c8179033606b48428ada95872c6c85d8ac715862d9a563ce351636066c0d68adc958738d456180070002136c0bc872f0e6e1ccc398878f0e161fb43f18ad71586001c0d980011c6a136c57a8b71070a0e645b58ac716fd2b5e27c85a30a352b1e71f853720912b0e5c58af5029606cc1c78007000238d426d8b1b062e0c64704816b02822b0c8428035033606640bc84bf0e6e1c2c563807500312b1e0d983a5000e000458d831506322f0c10581ef00b202145bf811b16b52b0e0d9839b000e000471a84db062a0c6456481ad218205e439b870b21a60204561805917f12b0e00380011c6a136c58d90bb15e62cfc5638b45005a06b405a8e82800f001c0d9463b80921f9428d400786862c6c56b8007158506ce0d9863b15ea2b5e58d81f1178607d4599463b800238d426d8b1b217618ec0d681790e6e1c043c5880d0dda2f6a31dc0011c6a136c58d8315062e0c6456f817902fa18ec0cd824d0322) (q (ReplayFast.packedGroup 6 0x44be09a912e9c27384c837514181be0a0289fc10902613a6e0898e9aa27b152c0f44e9b88ea3a6a815c16d02d605bc815513b913e227426851398a0614c289bc01306c144d60b581baa267056c1f0849aa24b1304263859e9c371b0435986bf0d723bfc70d816d02de4492075c27d04f603ac0ca40838d661aac0415131828a034a897c14501a1020e2b98082a24b4494140512d87ee033a895c2e5146144a62058434a24f15cc3475125827a0b2a206c40d06ee115a891c16b02de09ea890c54b15c1409673b82e1020e40925eac59917a9447e35586b90bfa0a7c31a511da22e134288dc5fd0c69446620580ed886a10c40768360a22f0d0419e8430a22b05bc1a085e709a1444e07382971dd944460b6816b145d38867108436a21f102c76a494982ae252223cc47908b9443603581eaa2170fdc2e051098c7e0424338881d903a048278bcf6f1e2d03be07782809e033c0424c4e358fe638d2883c03707a94416238849c8dfb04f414046eb8dfa1baa7a5c6d11e961e02881c6cd0935440623e84a0a1b70e8c7894f9f9f3e053a859c02d2166436a87fc2bd029d43f6077827ea1f700940bd50f982c6159287bc29d1d493ff60aa832185da0c823e1c7c30eed39760849003204d049e72e8372824b0494094812687ff12141ff8ffc9f6f1b247db495f86c202a4116495b92be256c4aec3df12b943d601e8196a1e7019404850f187421282877c10f060d43b623c868ea1cf044c16550d380820652862c6ab1eed3e7e09f8f9f0459430616582fe8e7f1cfc3ca8e84a0ab1de43b09054810f057c0434f9f856e01bc7cf50bd88f62f2a065c145019542ce3f280489d4b0594752408787de034a041c4810d1d000e04380030105425e01b8ee8945f028411645a58fa61fe42d24a2b94560b9c1678a2e945728ac16d8a328ddf01743775077826604fc065404d803e1e34381804c984b00dc1b04a05984a0d2a4c5ca0505ea262a82dc01103d53fbe26c8fee8e570cdc39541d7a0e2075a135c48904d5411e35990469fab05bc7ea4e0389be380a1a6c4dd0699414626c8f9a968b006c5a24f1188c63c4281dc4e720ed2e6e2c48b9a972f13645cb4fd987c63f627fec15720a13de63678f789eff05647bf4fb785b63ff27d9c4df0689301e2818c06979f056c5e74acf88ca2b3a5ddc4db17751fc601087f09f07008c1a54f63862242f27a8c4811ea13bae0ac8fb49d83056c7c14e9d86223a7274ac6e31d4906260758188968700745a14b03834e2c0a576c02515d939de170905a9cc705547db4e5b82ae3eca713c4791ec50d2619983488f031b443c04bd187d62f42712c20d20752cb60518e9486af0d5c5964c51826604fc0684c419882314447882d310f1314616a82ed10c13106471890118730b844314c2f89ce2f12611c4e306951e9e28185050d850f2624c87a707913086551897707c22a522f4c6b90d6617a477f4c098a920e0a603c54109d21342600c50b06c12ff601d814e8313062413f43c5812e0f841e24bf38002067c5644bed8bc2091a5efc4930146053a5edc7c90f69095e11c825697ab16542684bd188e20ddc80384a3026604dc22e86b30e812f3e04a83e51c4a3b3240cc6d110312f3604b83e30b0e0f225e5c1690dca12825e2c02521652d4603381ec966b1aac359868e96531b4c318481382be204c7e94b278dbe3142589c5871fc12b3e0848ac0958b055c0904ac182ae048a536cc2321a22d42523c48d091e2a8c4e28469154d002e20f800a937b1a24184400b977a0cd459a851716ca13640058ac108322b144de8b13188a30d45d280250baa3bac2998537148e30724decac508322d945de8a6d01f61364012834b0f061e343d98703137a2b8c5678af1884a4252569c06704120242562c3571c1a09bc536c6bb0a2e1ab431c41d183a2307221fc43f16ed1a8622586a10ded28e62488a6c8367110c5fe81b286af2cac5de851706ae2c8c248849300162bc420b839116522c942128a9307760e745934357977a2cd435686bb0a2e13640128357165210643184357866a10941a587830dd21ecc51c8357096600b42e685d5158a2cc45698b1e977b12442498b6906ca2c724e9c4910926274a59ac4f909e62cd25ddc1ad02f52ea6847817a96db180c1844b4f891a29c259acb690922124c1ae4af3835a4312573c3ab08412b8603381ea95832b0452183ab17052b060058af915c22b041cb8b6c95c310645bb4ac180162be41d18443083e2e1c26d848d0922123c2498aa3153a2a54560836506be398c0138ae117de30ac57283e1035a312a570c49717ce2c9c57081a120cd2b062218ac1084a125c6014ac198562b046034ad382921aec70680fb04fd2af61378242948f123c24980690705290e0058af893b3056c7134731848a0b2a391cabd13b11c0655f90e71569146e08d808487ff1c8c352434d8cce17c202cc5cd0be9002e0058b8700b22cd41a683ff0922124c27d84f915cd0ffe8688ad30042136c1ff8aeb15e606b45a187370e021e2c024880d016a2fdc1c28c2e87ff124c26d90d115a6008424683ff02f21cdc398870b0f161f8c869834b0a3602c45fb85a1070a25d461743ff835603ec5de434d966a14e400590d100b22b4c0108b8709b601dc35f86ad0b7e08541a68b77082e104c5b284191706425c5ca434d89b6) (ReplayFast.packedGroup 6 0x12145514bdf82be2f7a7fdc3d307aa1acc7fd500588ae1164359900488bf044c22f52598aaa0ec292bc6510caa134292ac5910e81494e05183d89ee3028c7b846198a0a186426847af8a8a13423c9c7af0f25491e1b6924708d549463d6879a9d7706ac75d52498916121c9244b8188d62e02927c487091217342014bdb890e12242e6846b17b6100a235c487090a11aa926c0690031492e24384890b9a492c764446b8cce11aa925cf2508051ec603180690e810db624584870a6e0db2024c0490e061ec2924c05d06dd491e3c787c68bab1b8424e410b8c2a3b5202fce3900be074c08586e6847b175411e5245809e3bb2921c53706e5490600d8048a47f1b3424c4f4b82ba3d2a89ed13d21961d0291ec5fb0c022f5291dc3170c2e1b0a919c041246548e60b1849ea46f14a429184d09c0b38140cc523588de2f2a919c51306c105f6762817ca053187421b42b9857240a28a6c5931c8a4534117509389ca424a918c011014a065c72245df8bc6177c36144398c321b0c2f18438a29b02940f64ee99dd2141c8a680411c8948be2848196a45b1ebc3c3522b87e617122ebc5d90bae1b0a914c15305ea01f4091440d8ca21032913c64f059548960ac922385d60c8a73ec6db1cf93cb604d8f2ca443162c0c086f8a43f184c30884d0a43b161c1f185aa9eaf05647ab4f2982b2025c367858707c63ca2413c297104d3d5e7ab80baa4370a7c0de52198dbe3a9290ac6cd2429485e369868ea42b056c1f2849aa427185421b4d3985da2b72665cd390356332a908c35d222e483e28786c2a41b161c2c48a52a4173fe4119859d222d48261f59044a40f41c400c8f0d006a08ca902c16b0469480e0098056a40305648bc51ff82b20c8a8fecf57017147ee56383d2a26f131489b51f9a3ea287c8fbca3105ce28fa8fad1f123e7299c1758a74a3e30b8c1788a8e913f227444f8018a3df1b7425051ed898245328f5c4b5097e15fa8e6c057006200dc1ec4d39a39a34e2563c36300761d0250dca2b14362b1c51151e9806e015a8f3c5430afd479617e8fb0a07b1acc35385be8ed7120434b475188fa2f2a111c6b30d4e170a096c5290a463aa2094c2d103921b3c2c48129044604ac096903c82531d4475a876b0eea0abc0948f588017002c5c351e382c6478636e8564a3bf14bc8eec6db0b89476e2838530a3b3150c3ac508d8d9a42328e5c33d2395475e11491c495231b343648a9095732ae455f846713a947565558a8b05da271a680cc9d03ea34028e9ce1d10253d4e0ae8f52a31f15548c751298c3244a2880c16322013e4e2c58f92a3a3007c6114bbb803a2eea3f8c4e10fe1443e30c910ea1fb188487e50d38a26434a7f2c4871fc9332e0ce8ccaa32f16c48cb51cf95522a9423289c8a39b068465f51cb8a1613422aec55d0f5a1faa656c205195938468da8e1103ea327a8e4c50309da14c2644c0c704311d0e3a18778840b081410181f71911471e03782bd0229300601b8c00a11f423c2fc43cf8a160f3c61251c5806a46aa8e1c6b30d7210e409e845aa3831f243c351bda37a35328dfcd7f034233128dec1a1198146ee0aa8f40a37314340c94f398d9a3ce42d54f419e8245f22d2c6cd0b4a1262645c1f7191546de5008819141546d60fb8e10a36736640d68c70a363032c77651799eb23d067a09178a18701848614ebd805e3af28d7c16d0425314e0d48c52a35b0e9c3474df989b613842738df8a35714340ca51a9803e3a2a8d3c4e509ce358a8d1c5cf0bed31be8d391a318dd469e0d6819f199546960d58c6ea34706b40d08c52a3431f8466dc5cd0bed315666d8c7d0342315266dc19f035a336a8cfc79906e146766388c5b83ee316a8cdcc6b033e331a8cccd8103ee33e28cbc503232b13a429851939a0207cc6a64bdfa2623fa40698bdf2299460663581ad1b1933a61699180939b1b344e64c5798ae06b40cf8ce8901b08a48a5404d809a20328c8c16f00313d861018f60a31f137c6fd518d8406325a7add1851eb5462e0fb8cf2a31307dc67a5187a30626ec51882dd14fd461610081f31a0507e60fc82051a053d6e67881f71a9d3d163678f451eb5460e8c182e905a628b28c1c99505a226da8c0c10715b932b665681f51a2145fe0848465158945f63678324a2f740ec6ad51798d9e16aa79bcf370b513cf63668f3c9d2f0574368849b1d2e40da8bbcf411eb145d63208107103945ce080811c903b2074339511da21e447203ac13d028a01d470e4a8787c22a1a8b8c57722a945be0b682109f5708e43ef876b1ced060e01781829c27384c7d5516d826a12828b5c2d905b627028b4c3eb0949459e1648246a2cb07140de8053033111ce239868ea2af0c0c10943c98d920f22740ce8100950cb6109832d00ce04cc8ab516385b626da8b0c3f70761457e16c8a7e8b3f1314264859ea2bb028c1ea515b89ce312a8acc09f0085455e3598209058e455a741c01d1d05455e2a581eea22f142c1ae40cb826a032a710d1171c4126e616782e505ce26e2898c135226145560b68214966b023c06746078c0e2cd28a9c4df189545460328063029d3e7e36086bf045208ac7cf4e678d821afc89e910d1ccd453e1598240a29b00ec1b0514b8a9607aa8a4c23920213fa60998fe8a28f0d0419d8420a28b04fc165514382da05bc47d90e711c5)))) (q (q (ReplayFast.packedGroup 6 0x376c09884270fb51e0678788f68ec70cf419f83411bb210946f045ef9bd217ba3afc19f18b91a1e24089308bdf17bc14b829d11ee0a0c16684610d0e21b40aa875f1d621ddc18e475f867e0d0478389b911ce117c495468791ee0b34230833f06821a1c808885f02aa0c743be87211e0e26e4463845f11ad1a1e47b82cd08c21d8c3af87210eea1e04343893b137221ec365831e8d0f0b342308687220211dc43a8935137305540848120927723dc3a2892b1276235c808875f0eea3ff4438481d8c7e1b2c3384745867e0d0422f83028bdf22e416684cb067e0d042f78245048e117c3a292a70c2e24ac498863f10da0424230833b067e107431a905f0d8a24b40ab8e35103a0f7492c4745883a132c12382b105420cec19f834113722c642128e01196a34543a28df696330cec19e833f1bfa32cc6f987451a2526e619d833d067e26e427282531b8632946858dbd00ba3e0c0fa853f17921e0a4dcc42504a60cec19f83411b8e329c6868dc10e8b01740fa853f03a61d1456f45ef91720cf41a085ef083a2ba412989b895d30cf41a08db5084a36ca2f7c4811172107477a88d306760cf41a08931164e23dc1428dab1b42328c6d18da70bde2c647c149b99b4610946d346a18f821224212842d0d41133e0d48f9c847b01f456e414382861b0a06ac02509ce035200ac0151a6a03ec63540d595d2035a00ac24901aa4bac06a819b046e00542618ef5032d03564dc8c6b067a0d046c28d6709ce2e5c87d8d8d0e5e035411e825904b6331c0db84cea5d7067466351a1a3421fba974c25121d54b9e1458c2e93730cec6ad49a3934626e2972c29d11ed4b8e5938302a5c3394c22b52dd852e0912070c0e107ca3a7a003c01d09c2001c0bc52798c2e49e2832c41d076931ae19d833d18d64b740cd8d5b003e359c83286eca5bf094c7ce52dd802a130c444819f035a06a46638d8d1a6a2c1c3168d231b22093c45c52db8d621a9c31a41838a02060a8dac55523694b661f692d4a5af109c22552d5867a0cfc95d4f87811e08423fdc7fb1f0e21ea969c48107693af629b8ebca5a3024470852cf9e4e2b3a966c6d91d7141be2ad906e9f0f3e1c4a152cb964e23da7c3c46512753da67c38e5a8ff71fec233846912691fee43a846310e11e967b487a50ff54b261f991e2a58f0eb41d785770121415e0b19056a58b058c20052c382c647ba960c603228d4afe2ce833d067e02b41ed52bd867a0cfc2c883da9bd30d040854d179a2e37a40fb8d0e9a2f07cc1008d16a57716441e94f959fba3e547e14699815a1a62197c2910c2e09f409a832ea57312d4260852324ed428639e901293470bb44d149b9934626e485052b78aee3c5295ac30304314ace1478efca563384443e52af931a3edc4ff4e3582ae1194780450f8a1e18548574c018b223002190c46906420bb471a8776a55b15042a186c2a533164c94c52ab8af615b426852a99dba13442a38e30a1ff09d487f52a78c2e41827aac5410a8e3d5215cc2b9064e1b0a509ca1307c2285224ec49f093a04dc3558e30a54b023410a52a38d721aac31c46018bf6180426852a186f21d0294fc61705014a7636d9260a523151c948529b841640e294cc6d50b894a5e10c806704254a5635486b90b894a4e2ba8212a5232b6c0f4806b04654a3e051859107e21d02946c615086948762b985c2a2d7055c23284988fef151c1068b508b4f1fdc2d34ee381ce43d20fcc2cd03f23b8a310c20103fe327a077c62101dd435e86b8b0ca27f077432b82ca880311f436b84a0834b13ec0d241a38056068a19cc02d06721ba437384012135068e0d1804aa27b14a490f4727832e38ec01c8e3081bb037439350498b9a424a7f1c3cb06c12b365a181ad15990f1e04b81550616122c8be90490efa44fc1e348278c2e209a1e3c77b0ff21df43d487150d9e056490e8587012e13541e380b90a6e01f403c85630f3e490a72ec4671cb93c3e36f8f0e936b055c232923f1fc6112a0f3c1e7014e44f24d1c9a3137245ac4da451b80ba146a945c3150626083c17f4fa18efa1ea41f18587012e3e8404b83e30efa1dec38a87f90172487403b855507654a2611c8d9e9f9312447e44bd98bc2090a095c3e322f102f62728bd8816f02dc09580bca50f1b2c084846715b94a161f685c48e27193c38952838dc63a92940d1b91c76171279bc3e51e6e3b3293fc19d033e317a629cc53197d3f6e2c486cd242a0f947ed527d8d9a48541f28fce9f2f054c7cb423d81b608f20bbc4db02ed49ee293852d09a148160b69204a4f314bc36d82950c7149de77f85bea4eb1b6c2e152738922124c92d52718752170a937c6bf0d5a170a8cfc7870fda157a66dd19f15bd2ea62728ba919b549b635f86ad0b7e0e6c2e2526b8c062ca2934c5cd080d499e26d8729835a2d0c3948afca4cb18142fe84d0a4c33bfc2e2525b8a0e0d72882c1110031400e801867082cf059c24f4fa39f460c8a1c0d25709a20e0422e500586ee0eb2163c1130cb20b1a5e8c507215d1ebe19f84ef0f5d2a4e1ee925b200a44141ee925b200a2a4c354846f205e04d424f4a9389161224549900517a2496a802c48509162a5c92d900508124982931c6ab0b2244e40dc8634a4c312242428a9ea00b496c1bb83dd24b611d4802525f86ee1d0292dd25b24bb0f748f1525b890e) (q (ReplayFast.packedGroup 6 0x95c390881b103a4b2a12bc1090db626e409088f702a60a74752884e849704bc03f92c3025624fc1b9894310ea22fc1798341067610842f584cb067e117c22b88ed048e3bd446d82391cee1db43ae825705060a1c76c852f111d04ae097807f25860dcc4a188bf049621d4095848909960cfc1a083310d8e0cf422f845711da091c31e8ef511b6183c7d5433d825e01fc961837312861b1c1988875117e0bcc1a0833b084217ac125812b09121fec49a81090c7e3b5c40d88150ee64b5c396412f90ce04bc166833d1e1e23dc1728373118904be03f833b068204bc1b984210bd624641bac46502ae1b24884437380fe4b02097c373025e1b44965437380fe451a097c60300fe242c0978469123104be2f5833f0682117c80b84570eb6040431e8ef5158a1c6c3908769103619c446288f3203a2382095c07f06760cfc1a0886d084217ac45e812b125a055c301893108d21b2417991091256117c473875b204a3bd411c88d2825701fc96141178b0e04aa03fc47b022e01fc03b8461164e23dc368848108ea219c48c890b021234e208bc07f090211d44a1893510ea0cf403b8b27250e23da06ec297254d01fe06e812f022e122403f823708c20cec19f8ef5090211d4466891910ce242c18780e30d92055c19e8373076215545938e0911ed0dce084815707ba0fb41fb916b120a0dcc421412f822e11ec06e8461090211d44a18875126a0cec19f812f076245841f6884f12462c9c0a98097077e23da097c33d0aaa2c9c47b81551c11045e23d80dd00fe244c08b812f04960cc4244823708c23bd4240847511b6250c43a89350c1e1b1c084863f0fb61f7c39087f3067a3b5c09085eb02aa4b9431b433d859a0bb43c0424b86164b2a097c0dd00fe08dc19e86cd09123bd42408475119a2464433890b061e183c72d81570c7e1f3c097824b0e590cf619e833f07ba0f7c1f2890522ba210a1b9cf210f9d0d4e36785ac822f11ec08b890e8663161c2c48923257e22ba08bc51701ba118408b884302b63b341f287cf1fc216245898331115a4afc435433188c242342c4824b115a4afc23a891e84971604351869f0912118419e833f021226d421486f701260f6c2408929077a4b2a097c6cd07be161c09741178976130c298815f053e045a06ecde901b904be3ed87d522d5037606e90571259037603f80dd09022c9c47b815d12620b3411b88bd0e8a24ac097824b20fe1df4436872122fd04be49589311f323bd414288d281bb21b403f846101ba23dc3438237117a04bc77a88d2825f0bb419f834104720a144738ffd08be1df449587211371037618d878080ff37a406e886d01ba01fc240887a80ff03742f7847b025e169448380230ec60174230887508ea0d1c4388f0f0f061e3431f88f70f1e1c340ae807f1e9a3e9c1f08b1a825f3c3c47b82e710b5045e02a80cb819603fa06ec47b1bd2118419f8341025e0374496892b02ae117c23b88e7204a24c206ec12f0bde0cf41a086a101ba241c08b8331084a095420e8cb28663095420e8cb4822f0cec1a08331084a045c658433186760cf46578117985e0ba496540dd86760cf419f8341084e037419881171bea10946f74331867e0d04198842504aa10747004331867a0cfc12a841d1bf9037606e841d084a0cec19e83311be609540ff802120910cc602e84cb067a008c1a387830f1a1e243c787390fc20dcc25484b106622ba40ff8bc525d20b946e28245051e23da198ce8b05e617c206ec33b067a0d0420e80dd1bfe37c412a811783fe30ba06ec11702ae1224215842d01ba1b2417982f5185e017419d834117d237dc0108661017a424c39784b10f1e0f041ba40dd86760d0406e8df704aa0084272908f0179037602e848906620d0401183470f061e243c787e106e60dbc25484b106a60f0c2f886e7187a0372213c33d06821d8c02e85a500460d1c3c187890f1e1ecc3f0837324860dbc25484b10a7614f42138ddb1bca0eec1cf8de2884f055c2448461084a109c2038bc701b2048438d841d0e5a377c36485f08b4b0cec19e83410b491a8623a89348b4b37442128dcc825f37a42f78461067a0cfc084812f0b4a24b449192bf115e0c4478788f702aa20e496c893f0d9e212419183dd0d42024c1ea484982aa4afc457831102120cec19f86cf1ef20c8c2aa86a1012a0ec41f7884e90730bb424089428b4b04bc6f485ef08c21e042d2891b10720bb43434839867a0cfc41c884922ba0f747a648399d823d3449783dd25a916962f7812f0f02169448292bf115916960ab846110be235c17288c71176169405188388b4b1b4c301833d067e0f5495e83db07ba1ae42c086b316521a4428b85550b4a244a46bc461067a0cfc46b80931e9a0f741ea8904920f0cf41a08ca9084a32aa46bc6d10616055c08483230d43121c19e83410efa1dd409886a10852376a42fc15708c202541df8481123111267ef91fe877f0c2c7f283be825f37a42f784610902217c3c0812f120d0ef617686d102ae0424780412f8da20c2c0ab8109090e0cf41a088c70ec604bc46b8ddb0852112437b83bd201d235e35083bb201d04be3b1833d068204bc1e184491bb5231e17682e5118904be09786d10616055c0848487077a3d3242fc10912861e040aa82ed077e1c8409043bf8efa398a1dec763067a0d041dd83bd077e) (ReplayFast.packedGroup 6 0x99c0be8f0f18820aa6009816b1982067c02b8c6084cf05f4100831102de05ac0b6889310fa220c1e886cb0d4220cc6608b5d19e2346c04a8159109e087c154877d0eea04c418680df04ce18241408880863f080447f88fb0b120c7a2d3c86711351286304914087a3224c16a8882863f1b1c2d3417d82fa224c37e88df10f208040c08f0f120205ac66082e5118505f6787817d063e218c1738858863f0804787816d02fa0c7c37e83d10302132c17682f3113623ec23384a1042205ac34d83ab19911a6e150816b02da32ec675839519ce385c71c872f074e43ac67144a19e1e0bb444d816d15850f4646482ed10b90c7e44282ed10a905f67878201063e05f40c084a110f90c7e0b7816d058a18f437e84cb1192225c46a885d02aa119c1e8417d82d605bc668816d19720b1431e84cb05423c3c0be84a1063e0a1c1278cd319be18b434d44a18996221444588550d9605543ef43d1a50e21ec7d3431f9e1e0a84265816f02da0b14161816b197204cc08086a704020f44431886f0d960a2418f877d0eea1dcc75a8f2d0942203c7b244a188c2118c250887287a305ac0b68cb905420f4466e88ad19b20e4c1d28cd719aa385c76290ea915b05ac0b7816d058604cc16286a7099611842348467126630bc251839b19a90f460b58f0f0542132c0b7816d058a18f465c8cd1158605f644d887d1146215c144846702aa4a1c1e88e090042093c272817d16191bf60b7816b02da0b1416186b10df922ae0b68f5a8b4f169c813487f90ea217243dc55500ee085a43ac16f02d64aca2e9c86100fa20f20e7c1cf0ba521b60cf8c6090b702443fd478180ee1e02100c8ab02d605b451782009093212442d889905de218242dc2d705b2215a424c89511620b7442c48438d9a161c74c8fdc84d707c400b816d25a1080645588491086080445683fa840322ac45c8201222221b445d83e1115a2142100c8b910f622ac100826a861f11947a6426b82de05ac0b6911120e208b441986b90d561acc049813f028a40ac1658f77107e20f441d887502ba0c3c41b8831050a08e40838f4b04d61194423902f1095080643d88ab02de05ac0b69071045a1ae4359813f20560b2c1008883110221fc11c8d20840322ac10088f5218a41c2100c8b902b602c424288ab109205ac0b686d1040222f445f8871206e216c838822d0d721604049902b115e233a45fc20102de05b469082a319f122f64568910840322ac45c820102de05ac0b690711cca08b4359914511dd22ee424816b02da399449242018da2056c42482011e9a40dc42d88e509962474232886890b711847d04201909205b4166885b11ca080444c916f042601dc2aa8fd8840307fc1008fd89173210c4558849124221ec44688ad127a161c245816f02d605b48889071045a213443686b90d561acc049813f20560b2c46c88eb115e3ddc47e48af861e05bc0b5816d0d9e05646908cf9198a0aa4155826304ca3aaa456c16b02da399243dc8ab02d605b4732887a911f489c17f48898d96489243dc8ab1092444443d888910da21441f08924911312f4262819b02d614c48df487b91564444421884902d6248449e884d10da3a9c662804503422c9c79488fc90db210c455884910f621b4426487b908622ac42483e507c6248243ac83f107a0b4c41848719d823d34436c3df108921ae2348f4c8d2b0bfc34a486785aa226242fc85f10ae0b4c44c485f85a20ba4430485b82de05b416182c5027e1acc902411782b2045a427c2d523fd2126056859d2409210e455907102da05ac11681370d563caa41cc1f5192d206e1fb8f8a8ff705b482147df82da084c108855500ee39723c0c55522a91db60b787639bd6093c6d7475d82de05b417d8ea28e8b0f741d946f780ee4552375c2fd02da4a4a373c16d0afa084a351c16b19811a860b68f868d3703ec62a46778d8e41ba265c113099519d633b869b0ce91a7e28481b71de51a1e2a78ae08cc3028c85245ef9556271c2338aa28a3b13ec26d81a10a3912a635c86ab0c610f463658e6f063d0f3605180a7028a12a4085921307a20f342098417258d12a61f684a88a7b382c6a844bb802a194c32b92368953164436d921d0b221b6c2e280150976164436d829d029604fc24987590c5a148c29484a906f214f432992371dee05bc16183090aee170a2d2c24f212514f61bc85910cb6178c2e18393071e108225dc015097614f432a8651246e164436d92848a7b0ddc2c886db0296124c3618613095114ee0ab815502a625c225dc377098612ea265c16f02da196416544c38812042a25dc4c5095112c60aa8153107d12a62c880ab07da0d8c1e9433b802a029c055801880ff1b3c816401580fe005419d84cb1a6a4b74691445f87ca3ee2213c6db256d0fe636d90f687eb06dc29843c387ea478a1e0c3db07f50cee1e0833b00fe0154635433ba59601fc63580450676415c487433b9086056403f833b0da2126c1df87d3120a388c95f87c511590f0644492cb051622e21dfc09707c23be489943bda4fe314a1b9c6b30d250d0600f8baa867f1bac025433d87ca16aa19dc84307c20f9448292d912250cc62c4908c84af056c93e424b99de07d4647412f8dc20fe42e1412b85c23c1203fcde900fe0cec1a0812f258621d421083730bd622fc4a182f3025624fc12587fb126a))) (q (q (ReplayFast.packedGroup 6 0x1c843b987a91d6a1fcc39686710ce6040c7168f671f263cb427f85cb1d7924b649481be925706fc43e492982d6486c901492389d215fa01fc03f17f9248603e8f7c923f01cc2a881ea923b434c1eb923292370f940ad8f0292330f8c4ae4913898a142428380430031243e29484bb11a60452485c2bb06051cfe35c86ab0c65060e39f81828f2f14240b5882287eb14241fa4521a18e1e5a28fc521094e147a483c50b241d005600a929c920b00548e948f7802a4aa2300c0150c0123ce00a92aa91db005495c48e7802a4062470c0152279236e00a927a91af005493248d5802a49321c0c0150701234e00a92568c33005430c48cf802a49da466c0152209231e00a9260918b0054903412d802a04b2461c015243d22fe00a8e1e917b005491e48bb802a48da45cc015201522ce00a919080eb005403a48b1802a2f52457c0151c35204e00a88128bd300542f448ad802a301a455c0151fa5075e00a81d6912b005482e487b802a3b72433c015208d217e00a8fd490bb00547f54089802a022242dc0152011216600a8efe904b0054412484f802a3b0a424c0151d5120e600a8e1c80a300540284019802a0062268c01509a10b6e16d901e90470054726854f24c9205633385608ff705ac3efcc6f01f6332a3b6c16b19961d3e0b5862d01f631ba3a6c75d10c116962e785a48e77137c41146fd8d6617120a1c14102851b9e0b7816b253d0d4e2c483528d470c6c4d146a185da4a1a34dc64d21d919de26d8eba8ceb3e7c15542a98c220aa231ec30901dd02f601080bc8ba7039492244a182b245f2226c6d11521103623a840c87ff2a4c5b943d195262c3a19eca9318250c7e5498c26855f005410d82011e190ab617091748557152c73342a989824462132c16d2331098e41c8cf8843f05ac413421d82da15cc708420581461d02086c1f3190d03be08692c501dd073681b8eb70449072e471810710c5043608680ef0afa46bc086c10d02de05b40778ea3040205ac0e5889910ae22940838157040a0aa466082ab043e08741318897039a3ec444d426384722252102c16f02da03bc7518848839b1214100831102de05ac36890370efa1dd409884a10e59072e086816f02da03bc7518201039223ac0b7816d01de3a8c10081c903960734424816d1eb605bc0778ea30ff60e5c1d485730746350c69f88ef1a8a0f7c66d410d81de3ec4102816f02da03bc7518263021a226a131c6e701dd08160f8816f02da03bc7518849040904a62c486cd1da21d3c19e410d90be33c2077c01701de07c4156885b021a1184608810d04ca098c07782010252218423488ea840f218c23488fc840b05b46784129839205b41568cf0821b099415680ef040205b40868fcb10c104360868265055a098c0778f0f040204a447181c9020e3eb43b8876f0ed21c843a98815245219dc41f88ff1e8e3f0c47c412984c603bc1008e630eea1ddc75a87690e9a3eb410281f701de08041318e630eea1ddc3b48fad0fe604a415682630cea17ac132876d116108160868265055a03bc0f88201097a13240b68d0f1f8623941028d11040e15fc7a385d2840b099413180ef03e2005c0b6855b040a23bc0488395251d043613282ad04c603bc7878201021a0ffc78780ef04c60ab4132810d040205b41e888e30392343c094c2af07560c7a086c20110c621bc430863f0392410408681290ee21dbc3b488770ee61d4c3ba844d1f86099c1b3928f10d10ffe47d88e90d960724709820319d10f4608482ad04c603bc365815515ba080c70442658d3605bc0b682c50d4e132c131826508c23cfc161c3ff08d20f42132c16f02da0b0c07782af00ee1a6c13282630d960404162863d055a2b7435085551eb51a867d3815d078621ca34dc0ef055a07c400b885a87ff21bc231887287a3119c4994265855e099418fc8ab01dd09960b7816d058601dc787886304c6132c47d84670dfa23240998101058a1a9c31e82ad04020c440b583ab0746128c6d78d0f19b223f4132821f0d920ffa157c2ad0ff603ba156c26301de3c3c17582f510c5098e0778f0f1202098c174887884c703bc100816d04c6224c351818111be1bf47e588f084c70a7c07782011e1e24040b7816d055a072447884cb05861bf449c810111be21e4243815511860a14131877d06390ab60b7816b02da32e46838d0904b63bf446f417d859e05f2131c201062205bc0b5816d050a367c6698d0904c6087409842678d9647fc7318830839f0ab40e782ae82fb0a1494440ef81de133425e84c9098a44ea077c17d1e1e05bc0b5816d22de084c14f81bb186203bc18f826700aa14bc620839707460b1416191e30d6604fc3a089751a650c7e78786fd1881099e0778267063e0b9c14288de863f099c077831f118503be0be829f02da084c8b7816b0752066c0b78013098a0aa46958249198234fc12d90eb0e5e1cec0c18d4106c603bc465431f85ce0bb442c426782fa3c3c44d8267053e3c3c48083d111c6132c47d869b02da084c2aa8c310a2e14bc18f469b88ce218a2d3c16f02d6169a1e8cf0f02de05ac1e888c90b4f0a5477e43d19e1e0aa411c88b2855305bc68d42679e1e240443182f3116505f6787817d04ce240444d88e3187245bc7878885011e0aa2133c3d10d420804133817d1e1e05ac45485a719820604413889687a3) (ReplayFast.packedGroup 6 0x1024219407b805e211400b82010202162407782cd10e240dc0ae91790efa1dd43bd87a91d6a1fe47e38fc306a61354418810308ca20f485681c90f1e38ba017c101002e00bc10088311cb61f4c3fc8821106a072c41b8fb7107900be08080170d9a08042c480ef059a02540ad807b005e16ac22f8f110ffa1fd438a87a91d6a02ec00d8b27040223e410f82db119100be017855b0aaa08042348bcf00ee025448d80450b123f8428b815b0d9a396c74f816b22aa24aa091cfb7110500be1008589012a1b3443481231ebe080404a858902b6048c3aa82251da2155c2ac855b0d9a12140b58517005e1eac38b80bb017201140d3802b02d206fc414402f840202542c481230eaa089476885570ab2156c366848506223d245e6833700c200bc10e81a702d23f745e7870f08c6198c39686f50c1a182c0c1421d84021d547688f49012a162411284fb0a2e156448d84630ff642b4719879a82d31dc407782cd04020c4400d81a721ae427c32087050fb6017c0e741238aae156c0ad87d50e2a1ea482c80bb0172006c7a4805d1c9d026e2ac855b0b12056c04a877d0eea1c5475a80bb01723b44112801b034e016c27d870680f708040808589002e0254366848501de0b341888f8f240241ec4389037039a156c2ac86630efa1dd43bd872d0e2a3ad43fc84ff0f8a3b441a9801b034e016c383401790ca0804080858900f6005c422884d107a026c96288530d8e048c1008169106e21d441d82391cee1dbc14d87531d3a20ca091c1070402026c24580ef059a05bc0b584b1107e0c8c3be87751ec63ad418680df044a182413482811075005e00b807b02460c1c0774017820201ec0918017043a099c3a888a484cf08047cb875111d50876100889b1f2e238a00bc201012a03bc1668013002e1b3c490889e824703bc09182fd0202047496288fc823b080404a858901de0b3408e4123964e01ec18180ee823b48043c0907a80f701ec08e875d122904760098017113e040403d810302a6080404a80ef059a01f47da907b0e223ac408e8941217a240208ec0ef059a05bc0b69173244d040e07782cd0402005c0b6885305f60be40488835107e46d47bc407b8202197426582010b1203bc03d83090206025475090bd1149040e36380ef059a080442588350c7e119c2ad8f1f104101ee08086c709960a84100858901de0b3418881f105ee12c403d8845109620fc245809b021218fc2338e0906461e942ac877d0eea1dcc3d48eb50e5a3c8c7c98fc309fa040a03dc4cb00f6119c484407b854201ec47a41038ba21caa03dc201012a1b1c2c480ef059a480483d91ff0aae01e403d877d0eea1c8438a87a91d6a040c3e28ed1044a00ac76d87490de60cd45e6882c8203099c488811d043a040448681f10402025407782cd02b6048c20a84790dd60bdc47288f10b1611a472d83c90f9e1f4475a87a31d623f1c08190331e5a01e403d882b040200bc37987491c2e3f0a23cc0ef059a238c265875d11f6240408484cc882b03bc16682010da23d3481b8f7f08c211a4232877d00ee1ea423c88e511e223a47e386d50aea193434d8367076a105422b447989961d7449c412381de0b34430874d09960bdc43c886305863d32080c21d023a24441338101024621940ad80ef059a080423c867100fa3ed471187d30ef6396c81b890111c6193c8a1447981de0b34232859f1e9a226a091c201012a03bc16688a511d621cc47e807d0996054c4908fb512661b14365871102122504758864f024615cc23086030d1d040610e811d04ce03bc1008101114a23ac439807d09960be40a98fb512662504388810905863ac49144101802e024410e811d122203bc166816d02b6040442b886109960be44378879236a3c42080c15b0dc608042e5867100fa3ed438787111c461e8c75887d31cb619cc47288f111d23f1c32683670202118422b85730d3610541da41018c9a03bc1668ac1020211e2339c0ef09960be449c46719132132c45145cb81de0b34084859f11320be426688a88b3f056c07782cd040201f49678fb4843b047413380ef059a20c4426883d0996212c0848465043a0be442984cd8d9238d210ec0ef059a3d3441f41cb8996212c08480ef059a0bdc41f86d11c690476488826701de0b341008311043a04744188845109a055c083859f0916026c41f8e97206e3d343be846108d211943d4813110a6212c7e38f93085a19341b384cc823b087448880ef059a080404a867102b6072c2bb915500ee02e438787111d6a3ac42e581070239172e18d820110d2172c910887e8397072c86e80ee839719c40ad8201012a0874150891101de0b342ba86730396218c8aa807701721c44758811c8ce7080407782cd0da21bdc7bf467184ce24322e5c8631f1a21522cfc6eb106e3edc42944cd88ae1024423421d922203bc1508307002e024410e889c85b73f1c7c98fc3244242b45eb87a084cf005c100821b002602bc964859f124a4b144a2885110ee054c2458201012a123418884cd002e13244608267062605a437285cb11de041c91a8937022a196c0a780df02621dc416d923b11b9172e0a980ef0402132c17b8937114e0424233807d24523c9c7da4267928a214443b81530402162c245882f01de0b34188830311fe132c3658267126e3dfc3be87750eee18fc233807900f6)) (q (ReplayFast.packedGroup 6 0x2c7c012824f01750a062728281068a2fdc5ce824f0bee200425985370a722f8c8688b3c850313943c1878909661f842fb824f050214dc29c829b21a22ce2198c2db066a11845988c4d17f614048c783450f06072c2e48330861b0b6c19a846103961724186918f0cce2cc45fd8501068a1e0c198c4b30a6e14e4536430d88c20b6c21083fd165e31345fb828109ca093c7cd819f01f62baa16dc6ad0d6a1184347848d09220c3420b8c3b188a109419882da861b1ab435a84610d1e1234248830d188e105c16d8c3f084a0cc61918463153d0c8e2468491091e1eec55b430d8cce0b6e246848f15560b0e553846513950a6e248848f1742103c60c42818922123c5d6840f187509ee1ab8b9504f62e1c26d84610922123c5b281a1068a00943c68739217e2d54207842084f72e1c23086b50d5a49b4521839d07521a3c246849316ea2e3c2d186670e01081e1038b5484d7254c4a68463129d09a62f7898d08d2283a133c149027603fa12bc03500ad087e3ea8131085a126a10ec0fb0c69081e2078b76839f30742218c34839b004402b41cb8e9610820e0c4810c063bea091c5690ae21342080c56b0af2230a05dc4e30cce1bc4764409b935a119c53b402f8ef61fe4363858907ca3e3c840809b0b59005e45a80bb002e05bc77a802f110e08040c088ca817702ec0b5852f1259037e30a86348177037c00b820102de3bd441d802f0202060405d829f10650406017816f02010476690824f1b05040e646824f1941037e00b816f1dea00bc06f829f0176232c080c25b04a634a206fc017164e00bc0b78ef5040204041ee91e301be060408188dc8203080404a80ef059a048c0c088c911ba05640808589023a40d47a0907b03fa225a091c201012a03bc1668885112205640808589023a40d47a0907b03fa21f2017c16f02d600ba080c28b050a220205dc16f00f734f41278d18802f02ec00b852f1252072a00bcb270026005c02b876d0c5a01ea00bc017017620cc44285eb01de0b3408088930db61b2c8ff87770fe6392c2aa866f0c7e190444584cb1105040607786890d06392a05dc0bb01de0b34100816d0382048c3448101039a224441988850d9e3dfc08e8077256107360e084bd098a14c43b641018382048c077868905fa09ac43e876d0c5a21d408088968247070405d80ef059a08040b7816b02461db43a785171dfa040446e883b11be162436385ad0ffe1dfc8ff8b271191048e25e84c9024615fc135887c8247224c4198891002e048c08e8884824703bc8b482f7111a048c42a41c18c0602ec0e081cb01de0b341008b27061224a428b86291e5e07347a688ff0662218a0e6c93d109a047447e41cb82d6072a0e0c6030176118496181cd128224f442686c703822c9c10341cd81de073c43c81cd0585073e077846908ca24e40e6c4cb25c5072e0df862d037507061008589012a169c46c816b02b20a1403f8f570a2e011414f81c08173056c05c4169812a246a05dc3dd23c602ea094cc6f037e221a05dc3dd002e02ec094859123bd04a6488884107ca243205dc16f02d602ec06f876d0c5a188c13d810111ba20ec081c3e511b10406100816b1fed037e448883307ca223205dc3dd002e05ac2c886db0b8a18b48e683bd110d01ee0b583bc80bf408c62e402f997a093c6674017805e2444420801700be0f84481405fa5922432017c01710820f8c481401781de0b3410081010b12005c017807b012a02ec02f920120f640dc0e6877d0eea1dec38a8eb50ff21f147688353003600ac29c81fd01bd02ee0ad80950d9a16243d587a31f821d5c38b87f51da2089405d80b9210216b4015801b0a72037e26a81a71f21017e080802f00f604a400b815b04021b3424285891e922f34081821f00be3ce479e8445088e087202fc20104ae0da41b58337012a037c766891b179e2c4c3e7801b005a135427c87c10ac639b43f4864300be0ce422540df8402095c0ad8465088a111c06f8fdd02d2388c3e9910281bf0cdc0ad8201012a1b34242858901de0b3418880df1fb6440c1df84d50f9e3a7c00d802d1d6a1da439690d7039e089206fc3510d9a12141008589062205bc0b582670b5a38f43fe87f50c1210ac7b18eb501be072c11242678a2e135427c87fb1c7e38cc3f5425786d6056c04a86cd0b123b447ca87551d6a1f5438a87f522d602ec84085ad003613547e6421f802e01ec0ad81010d9a125424285a1040205b412b8fcf09321114223816900ee08741fd8c8a843b0d441008589062205bc0b58b9b0b563f443fe860908563d8c06f81cb84d20a0421b88d082d3056c10080950d9a12142c483111fba210c392870f0a2e10b475a872d0ff608941348182820701ec080802f0252005c08182010b121d547688f490d9a1ff484085ad09aa07dc56b879f215904a60778201124e23e417e82f9114221a47cb88e48207056c100809501de1c5405c8103124e23e417e88a100fa21a2081c15b012a1c5405c80bb0d9a1f5424c9215090a0c447a48bcd00ba040c2168131023211b43e3878f248642b40944103812a162408187f51d6a3b4411290ad0f223a12081c589210216b49218791213501ee0178101002e1b340778201108a214c03d883f05fa0be44188835107a055c08381c91f861d543ea87a91ec6440c8b58f9301be10b44258351108e) (ReplayFast.packedGroup 6 0x274087848e8dd71ab4262841f0a0a142426086e500ae057c0618b27104e03ec00c80f10c6a418412286af1b62052408783028dcb1ab4262805702be00640458c8286ff0dfc22c46e384a2092468d46c7892e17ba362ca7314d60f7c53846c388d2118c4e246b5821e0062356c4ed0a621ab435c86db083e0872356c05709da14c41fb86db02be1ab435a46bf81f618d430882448d77287c5338a6f149a298c7a98a708d6b49c406846ad87f20fdc36d85c30ae615dc18480ef112919ce27686710bee0e141f783db0156015a338c591227119be73e844a8cc71f8c28f43f187e23922321c397251d190618b80e7029118362978f148c17029c04e83fa8c13057c0508148836306c43a18e928bef494c8e645e18c3238822efcef70a8e0ec22ebc1e1021e3ebc71845d18b72172e27491da8b930ac472343cb87960d9201ec03d0072052226bc4d71c51171e129819d13f110ae18c8317085600022d5c64f05f21a4a2abc6211a55032606480c301ce3bd40a488130aae01bc08a45a780de05222d1cd9b035a31ca01fc3f70aee3d0a005c00b007d167e00587968b17002c48345758016208a2acc00b25590ae600582b88aaf002c87f450180162f6221cc00b087113fe0058bec89fb002c8a844cd8016177a265c00b0bad132600592108963002c702449b80163cea249c00b23b11246005923a891f002c72b448d80161e9a23cc00b0bc111b6005885c88bf002c7e2444580163b3a20ac00b102110460058ef0871b002c3ac43698016213a1b0c00b1c990d5e0058e548503002c7464207801639620e8c00b1c81053e00585c6829b002c36141498016053a09dc1a923490336461863480930eec016804907d10166005803f06c10036005816b0cf21a042b58ef109a1002e0a4800b06d2008c1a1820680170da406681d1001a2e0c57c84e7004a104c09d8b8708be3e741a3800b03561e243f080fb177201645e0413b85020da401283470f061ba40068b83071a104c09d8c19029a2c9416d8c1c82770da401283470f061ba409d8b4d163a053606686bf029a112c71880cd006a05ac033801882772df435d86ad001a2e0c20a8445084a2ddc20886350506074409d8356882b10545c38bbd08bf0da40e881a11f3910561b480cd001a2e0c249909718061054582839f181a0d240e8878d0e7239aa225c035036e3daa223c2ed1e9511160e88a3886d30da45b2443f87ca2842216c4c1097214c2215ca79030229621abc1d1169d03361ab80cc882b00341d08b82871b00341ca8b8286d700b439d4351835a3e72066c0cd001a2e0c1a885eb06d22b64012841315c617341b54369801a106c5c14351801a2e0c20e8aee84cf042471a40cd801a2e0c35686bb1732099c1a880cd03a2123453881d1001a04ee40c829d14cd033603b81d1029a04ec1ee80b5019a259a1a8c415050200345c1836906a20eec2158b01071a2c2a1a8c00d17060d441d383a117cd0d465808351162110ae0068b83074e0e545f1441583a2124c5354369803e0d0c133862d040f12442478b9506d2173c2e6820687fb15a42e1436b83a22b647458aee86d307445b28e8b17290d460068399170507460e8836b06a200345c1841b16ca139c012834b0f121ef421f4351882a00345c1841b06a22b645ee89d307921c0c3f392730a3a2e1a1a8cacb21622ef20e8c41515ca00345c1841b17de074485889ce83a300345c1841b17de2b9400e8369174a0ff41a8848f09260d1c3c1878d1c721c0c37683c9033606b40b88b2b170e09bc1df8241048a38ec00882b1098e086c5a4838303a1105607d835084f713bc13d43fd82922e5412a8b5e87930074015819f00950efe0da8c0a86d700342098b8286a30d445ac4369849e00345a38b8286af0a0c133435182920a0c35686bb0c690526006841d170500360a4800d0d5a1aec31c41b38f1e1ecc0d94339803a06a45d4409b813611a423189aa866f007c5d7433183ee2b5a12bc219042a072e0ee83028293072c356800d0d7618d400686bb029209fc5ac8b1d033a107c7068b6516aa073e27382491f35072e0068149027641d428481cb0a62073c1fb8257001a099a0e7c509039614c40b581cf024649ba0e5c4eb0395073e00686ad0d76446a006c00d0d5a1aec1988631001a14240da8331039614c419b81ce8397118425c84ed03950cde23086b50d5a449a19ac5090a610cc60bf862d00150c8e86f8382861b12fc7b7400d801a180c0e742db884a3a1213dc5470d12082c2bf41cf891a123c2f78a4708ca118c4e5400d839e1184006842121922e541278b54839f003407d8b1d1596067c8d38f9b16c9003613d800d071e0e6c20b81cf186630ac6148c1509ca173421284430646100c3d988010be1073e2468491039e0eec60e8c19092e109454f41cf891a123c2498a97152a125c0e74281a4e62da213dcb6924e609ea006c27b0922124c140800d24b6303a006c28104f6139416d830d24e6303420b8667180a17342f88801100a1e3c3d987ed06622ffc2219243001a49a2198d0d107222d043998b04861b1244249925b17b90b6e140827b0922124c16d866724b6303216dc4e5068a1e243f08343050209ec230829b0842124424990c924b62e7a14dc4e5049e468a140c2db061a0cc419a84610842072c1fe90c90b920a042808b2f1646))))) (q (q (q (ReplayFast.packedGroup 6 0x2d341dd83e682cb059478b40618a7e01822aec55d07d1018603083bb21b22d32428cccd09ce00ac0cf8c4a909f07dc65b86c70056067c8a9484788360eca40dc54f03d1187e18b84d10c3e11e4075480d8a9e0532155c3f703e244bc70886210db639f42e1815f05551dde4fa8a01050a27f23a7caf504062e2a0fcc1f919591b1e8c58d60809b353463081ad009916f66a6852b835a3182292c06f03d6164c462412fa46207a2024c12f0092442c02a881b108e3b2c0f883f71fd21bf429282c9230d149676587771c4904be0cd884700aa206c02481bf221616840588643009b35346308d4109b6007485940498092206c02a88471d9602c40cd81f10a4a06d4784804d0b720ea47128fe90e9e461c6608c611a7e00ac8ad404d809206d478485250a56206c02a88471d96066c0f88f5b2242247c09783f70b861b548fa8fe901de02c46a28cc11a9e318401591531a7e0e9c2de8d4b0d8e3522024c81b00aa211c765819b038a14ac29280490b7216dc22f8fe91c4a1d3c02681f1230d01361d48c611a7e139c058804c809301540dd881b108e066c1fb804903e23d6c033880d0b861b54426cecb23e901260588d451a9e3184270801d0092013469f4049816216841c8928f1a8648cc0248d4083e707cc599484b83e633e2086d04303fe0432422c1f11f522112424cd2b03fe323a3f5c5670ade21243f546218c4232441018d4e908f211c82981f11769211e297910a908b42dc599484189b213546b0483fa5860e7c8f1483d8bce430241dc479117520de07681450e8120d630f827c9067058474a48318c3e3e02417c5290db6148c31383690d5a0c02416c6f1061120ae0f6914d0a1248c2238c471219d20a62a984d0904701bc0f647238e4611a423189d090431ae43558634902b141c81447d585021f52408c8c30c6106660de8035037a30b435e8198900b15642bf46598cb2439a400c6d50b7d0dee1bd87408dfb1a9c37e47f780160d8a3fac03d03211fce27e811489632f0c09b910d097e12c23f5c61f02991fa635882b504f9065e01c81968fcf004446241c1838249aa252c6d30921086e252839f179508062c9821b04020c6436d88c302991f6e20881968fab194c268461d9f92187426847c78dc248aa3e2c65709a11a6e369869a8f770e74898461f8c3e186c26847ab919a11723d3c21b0402166c2cb87a591ae12a22a6c54d02991e8e312862b02991e86948822e8f37151c26847918436080418c854704521e423cbc2b705fd1a1633f868502991e4e09c814b01a51e463b7857e8f031b4c34846338d621a9c319445f81de028447b85931e9e3fa422f87f68eef4a648fa477193160ba4175899087cf1e4c1f44347892e0f9c91683468d3f16dc27485470a12134423c8ef50d3d198e8e886630f091dbe46183688e9f03bc3a7475d89b228123acc0fd01eb03d40a4475384de42e231dc02b09f618ea34ac03500ce1a52321c64324651d3e43382c8833314bc36d8ed924f210440cc474d985a18dc27788c28d2b03bc00c401587ee15c42b488bb0029019609f813307ee034403285911fd2170400283ad1812425c22891c320da164c89085a10d2a1d343a747518cce19b46a8474d8e9a33e467f8cfb0ea633d23a6c7511aba1d346ca47518ea21d346c08d6b1b121d4e24b842514811d466ab8d53092e29042128d588e9f33f46c78d5b0e9b139c8cf83448d2b044c7ad83f70b820c1c35986ab0d1e1a5431692188c7f042431f90028e9700c4883474990921a3a3a1c5871e89114e46984528487131c121473b83ca0062396d18d1b011cae09c814b01a11bde37b89628e4b02341d9807304291c5e46984568e1f1aa435c85c28e0f177446d4705842a0adc10c46f78dee28d2380d1891ad51bde1f08a3a880b266c69d40339cf22052002c03300aa00120e5c6bd0d5e18d20dcc61501d9001682b90970066066c0dc81cb000a14bc1fd40059a66359420f84171af6360c6bc84e504a610942e685f51002202c3d98739080a00140bd46bf91ae0332093c537024d140e8f18974846701c4036848e839700cc92e852f12e900ce0e591e30a0600cc4ba8233006a004c0e584ed083e105c07d88270d7d0ff62c683fc8b8f40e40f5914b097e49d42984033846600d401981cb212e107c20b80fb242635946628d7b1af2360c2e38d328d7f1b6c35f86350ad2230a35fc6db0d7e17a62f485c28deb11e412246f380260044291890e88ab1154229c54d0705050e22981428de307041b446eb92b20f8450341b1851206040d846e5950e25ba36fc97d15360f8455546bb804216922dec8d308b9155e26e8667234220520e5c1cb0a060e6496183fb0b6a16f41c2839b073a08cc01a80330026004484b84ed082e107c07d80f724261aec31a92db0d7a230c22b855308da04540ee82b7143e18842ab8d511a8e33046a085c7884a171a35dcd8f209632646b88d8b1b22008485a46ad862a12ec0a641cb8466140c1c2839b073200d400984ed104e2c9c96183fb0b7a16d420f86bf01f618d496d8db11df6230c2a981cb0611140e0278232881f391c34e840e84671bac02b86ad098a107c28285090a06057c20d8c110dbe1b941cd80c304661bcc3788c8901f6006407892db0c6a40343578149021e1aea379c0fb20c11b7e14e86df0c691bc618183150032) (q (ReplayFast.packedGroup 6 0xce6129833890870f7c421485590a223da412d1f123ed12c611384b086631384198469fa0e2239a339c851104901260248b5686ff19cc002411182220dfa2ebc0a50bad182618c86088b571b642d541238d3e048a429c3e31e911a7e34f801690a3444400b406582fe0192224c15308910f1e1f183c685730c4c15c484f8d72498a11ec2e904790c860ab832083fb07f486b44938a82124a0c7ce61031e4452426cd610406324a395c015002e1caa424c19d198501be035806f091d177e26385de818b03141d8483d88ea0eda370c6e121f120d681d8d2c8d471a8c41a46598cb20c0a41ad07d151d09e641a816b04f120ee36d85b50de60532415c21503de20a610a82b104311fae36d816f0b6220ea30fc5b10b6e142430f47c7a24622fa3b7c4cd086919be0ed82ca87ef1dbc30081ca807f180431a4015807e023c00a43f1910e22e2180c63b14163d2c500403f807e0c02024c19d000100fe024866f007e001436d83f0807f0054337821507ee00fc8b08f7108ea433a3d6c98d141e0bb45004731821e1cc23b6c42b14151d7620484588e57216441446fd8daa23b42df858d0c0212a2361cc6d033e332234fc015011e45c2180c3f7060119be2bb801480930fdc02443e7934e299c1768a7486032cd400a40499f1200560248015060214bc4f2430187ce0c0402a81c48c3b18740a64661825a0e32321c6db11d918f614b922e87cf0054024829f13c90c06024801513c90596771815f007a18240ca40c990da330200ac0150336032418085231dc605947764301802a059409d41818b2646e20b2c19b01920a5c1fb8642819300541de804902be0054330906b164e3c244138283030228c200ac19b009e005436a830102ca05ac842844f089614249178f4f0fd603242e1416586022c9c413906b1e12145c022819b00920592180c0150daa421c2c6858f0cde12a210ec8c3102219e40a64015833600542279085009e1b6c34f8523089648bc7718f4f0c1212442a78524802b3c24022819b009241ac4138b27002a16342c7821d0a2e059210ecb270c7a1e9200ac3f70db61a7c1fe801501160c0407788aa802b1b6c2e1869f0e560ff418080ef002a2384265821c860314a459386db060218f41f3469f8db6421a34acc2f1a7d19be3b686008c871b6c0b592811e9e164c73e8f551e3238641f3882a88bf0a0445d4411821e38da0c0ca3b142e28a451a8e9303023adc79643e9911e0c220fbc001033a07da1ddc5dd10b107de000819f15a106c60ce8ce082cb28c44f28a17147606c4514406580021042024c0650ae605941dd8ecb00ca01241f4845f1c4a47d40fb445f8b6e13a42dc8f090a12117a0fbc3bb07d2059403280490b7235142d080b119e207dc3c9850717bd17be0cf8cc087d305941dd80f581de022c455404d99e235146608d4100c2350a024c16500ca0fa40248e250cde3c240b283bb00ca16840588643009901261f483bb009216840588f4f232619bc630804d09b6007486980f519810fa61dd8ecb23ea059403283e907520eec7a780ef009216845ad8d3f0bde00d48d587c701160eac48282c31a9517be2f7919287d305941dd80651c4a1a5478441f7872e35041f48d4282cb44b40fb81650cdf0eec426416580ca15cc03283bb021a151c42280ef03e215c40b285b70b621a7c1f3929082cb0eec03283f718a216846a686fd02ca35043378d3f071e0e948368d4b08ba0b0a337c4f9192200843ae81ab01f621220b2c3bb00ca0fdc02485a1016230043e38d4d1a8a059469f838f074a24746a591bd0c75059656f81650f0a33043d68bb1246517be0b28cc0858717bc36182c28c77283c50584691319171e46684588b8331ec0d68de68abb0b744d242c58dea0b12229c6db08734a5431c413b82763ffa1a2c43920521342007c4d9001e0d12227c593238907d665081f51a090fe6593830887cf230c35643cf998a067469943bb87f207dc0f8830886bb358c1278d1c85573afc63142a9992607d467941f78ae601961fb80650b81059601284fb03421d7207ac1a70c7503161c1844f076d02fe03888cd070501961fb8e7d0556012405881f700ca434c05f8391018a0f3c42840c587ee49d205fc3f706ba01960fb82a90776019459683f71cfa14a429186db03e2012415585a10162088c6b591851a06170c6a78fe90b1a022c1f48d75072230241ca885108b6059442a4065965a1b6c0f882ab07ee031405f866f1a062e2c6b58ccd230a170c6a780611aea01a4604839500ca03d422292831166214a1ddc3f71cfa14a40f880490556019c2e342a983ee0fdc6c041f787ee07dc36d8e4905510d7694782a9a26e148c1ae85290db6170c2c682a9239507de0fb83f71cfa14a429186db03e201241558b2d10ae0eec1f38069123e05ac0b28e3b08a6124460488591fd23d6c1ca883d08b50f9e05881f1055607dc42b83bb07223c2448f884f03e23c2448f8c5a877707dc27085230db607c402482ab07ee168405885c31cfa448438091991eb633dc29b83bb07ce157465b865d02ca0c2242bcb2d0a52148c36d81f105560fdc2d080b1018a02fc33782230b8639f4360858d22421c0465b91991eb60f9c67b806918120e5403280f508b64a0c42ad11510a7196417f48519ac2214463843e987760fa492890c28a7f280c174898e87cf) (ReplayFast.packedGroup 6 0x14fe0438637164e0fdc4de80870c6e3b6459381650fba1064301841d0ee2116c1348d4a8a3722fc6d2417d93c6277c4ee817d13c10fde0438637164e2db41fb815f03ee3e140778505811622e21fbcb27010e18dc5b68b270a0a005c043863702ca0fdc301830487ef3d6c31083f71c851416043843fa0d230b21f8c1611171078e20f906482371bac505408783ee021c08d90db1f09046e0f1808702362c9c84481650fba0fc400b851b0aaa145c21f810d137a141221fc9eb13da25544c483051e6e119471389e887e307dc1cb83a311b21d0208dc08703c642240fb816507e22c9c7c280170a3610fc2aa85170a7e046c1fd8262823727b44aa89e713c618544c48f370236045a28dc4e90a8e146446186d30c6a224c246860087e3021c0fb90db03c6021c5938165087e390c03b85170a7e0ea41d186151aae34cc42592df1a8a26f46c1408783c6145c0fb81650b3e2c9c1f88f33010e3e1470889eb13da25544f189db07ca056c2c483531fc21ff43ff87150efe3bac7ac811b1311021e1f881f7010e2c9c0f1859f07e207dc0b2809100d223643d883db0742141c29884eb25b6485c1848f5b06090fc6593859f03c6145c0fb816507e23e14708843f13d627b44aa89e713c61854366815b0b0e025c7948b13003616b440b87fd0ffe1ea43bf88531eb21bb4839851a87e3059430f815f01160fc230fc16503c610fc59380770b3e145c29f861507f6466230ac9ed12aa210c4f3459f83ee167c7218b2703c618540b2882d096a12dc27584ed11b24b6c3e6885707b20f6c1c392170c3d215e1b1920b20b51f3621f83fb0f9920b62cf8e4303c605944168857123e0cd4809485782ca078c2cf81f71c8620b446c85310a0e0f6a416c43f07f61cb44f247cd8e5a40ec6ab4743a5a60c2229fc9eb142a263c501853f0e862842395c16d0ae918560f1816501d23abc30a88151dda390c29884eb0c6a1b4c30fc87d060b27ac4f189ed12aa26247c789ee83c742240fb8165002a005c22f83050b7216c459381e31e6a187c4f28015002e16c40f18b270eee092a30fc077072e1d044f28959140e282c50089f107c21b444258f7e860b42240b287dd0c3e0c1222fc015002e1b6c77a86170c6a1d6c2ee845e860b2c9c2918529060a1cac70889e4860b005400b88210b1a216430089e51da60c12395cb27002a005c2918529012201a430889e50d5a0da4182c3051eb5187e0b280151c86187c2da89e50e9e005400b85230a522c9c41686208c3f39f448f81148c231ac4308872a8b3f05b40fb8f8507ef3bb4033883883ef04dc78e4165827607dc1de816b0a123b8c07f813702ca13a48cb85310db6078c79a872710ae187a0f1c54711c505961de85090fba2c9c0f1842d11b214c427592db02ca1c9c77a84a50612459a0b2c3bd0a12078c29884eb25b6236459387dd03ee059472183f711a2167c25283088b3f0ef42848b2702fe22a43e643f7877a078c3ee81f70a120594721853109d6188444e8a1e83c70ef42848ee301fe04dc0b58b270fba1b6c29481e31e6a064c77a86170c6a1d6c2ee86ad09760b24457830883c71f740fb83bd0a1205940f188dd11ca078c1de85090a521b6c0fb816b164e167c96d849107ee38ea46ec3bd0a123b8c07f813711be14a40b58b2711ba3bd471d859307ed078e1de85091dc603fc09b88df0fba07dc0b2862103c623962da85910dee232a0f1c6db02d6167c96d86350922238471d81e3207e287a3e6ca31147628a451b828920aa1f32471c6db0a4623842ba863491b32084275913891a3101446c88d091bf00548668e431e6a3daa46ec62111160bfa46cc1a9040631c2468c1a9189d0fde17f830903c60fda44ece07113a094c6a848cd87b202ac7b548cb98ce06a4699437d898e0e1c1be8862918b167446248c98c2a0d8a462c0ad0469211e03e89c68e4f14243934115908e0ec201ec011022a00f22fcc4ed066917ce2a5854f06c114164108504895717e425585f291431dec3fc88a09183372c12782451b5122fe1278dc8916b31e412786f518e922a639e90f52425229e2338980914b14447fc48a3802a259a288ce510e7a10c4219851121e922862ad85a8913f13b48ed450590e613a42bf85310a0a1a1244ece071a55226e45883d285cf0b9c54782f313752266831830290cb131c43242d5941e280416a89fe85cf0b9c17289ca830710940c143df91320f7c4c283e315650f7e1ef83e512fd128e1d384a29133261c55f83e1156914562c78514912f1af43578638912713bc2ac86790afd224626d8fbf02f1223e0508a2e911b1a74723488b9c220ac43104885a07634fa441c57d042a086417d90ca910321bc56f454d8a9215323d2c5490b321e92434c1f110d121fe28e84db176521f618486208fb700d48eb84910fb521e6274833490ef347c1278d7690af0c5c30b85588b5f18ac42b43458b5e0d1243ad0a12089177e25f84b70bbd21ce25f84b70a6121c635886a70c61102e20584d090df39c4874486d870a115a434c91f1c210876369821c80c32ccc5b3806116d5219e42286850219219625c857e887f256c509895b123210fa431cf0b0841218645883d890bb32740ff8d4c846340c40eb40a1a10a00d484180a10461215e312855911ad1c8e24a87228d5b1b6c356473b82da1cea006c5790019))) (q (q (ReplayFast.packedGroup 6 0x11523cdc16d0f35239e00b80151221038636680e0843f121410f41998a5e066241dc1411075140e1ee85028c7f119c31f470782de1c1a0c7c18f21f923962c18585096521765258a4508ce26620ffc8e510ba06b462781ff18c123967ce8d3f03fe324a471ca23132611a451042d785c60b5c1788a808abb460c530855d143908ae115910c81d7130430d80ea8f8f0abc43d8e30831b40c40c686b90f8d1856354861491bf056c4a448dd8d5245b246ac14b0d821d02468c74107aa16641b147638ec629ca407c3b919fe203c6b947cd8e7a1a643e647f587ae434c3fa48c9867622c43a048c19b0619ac6be483798da02d464d461d8146105c14f83a5002e13c407d861d07360a5c1c783a9085a172c122889b0a061bba30ec0fb01460a7c1d28283071e0e6c1d4857d23c612a441b861c917f0cec3a04837852e03ec20b873d07a6140c3778245048220dc26080391ef6064a457c18703ad21e61278d248ddf319c6b28d7d1a4235bc64b8d79003a00b437740a381f6028a41bcafb09822c1a40bc271056a05323d1c33b07b11dde81d8d5e8edf0c54120437b80320cec1bd435f86060c541af450b8a1642ba3a9c33b11aa0f5230cc29f0b95083e10790b8886b06d419a435f8292242c0a6420f9e66083a116d20b015202b41af420f845a48cc25a895e814720fc051420d999e067c63941178c32406a051c0a30afa045c14e820f041a13a41d1839707ce0a7c2e583350099045e14e80a309d20a7c08b80cf1f0a182c04f8531098a006208bc0a3053e15f40f88555002e1d4c3b782cd086a465c1c6890b01e603e40a4833b12ea0fec75381168edf1d4c2be81f107ce17ba01dc03b015d17be63085ef11091d4e051829f10f117066a282551b05010e0218018886b2d845f9903a81470a7405142d5941e4abc5054113906e10d2051c83f0226082c10682d5019e3e14051857d07ba07c414185c124660f9c40b42d58226082c0e382d50ea615f4141876f18de07c41f388ae8dcb1b9429e476f940228344ac903513e11d4e0f881130416066c442857d07cd0b5608981d5053e15f42aa82d50d461dbc14b887485ab044c0ea829f0afa155416a8753052e1cf216acc6f20260b543b7475387f60e2434c46eb9abe06b463145c1837e1e8a089c113050615f41d1808f0b8206fc30ecc6f0f621dda2e0c113011e0e5c1d583a30afa083c0f8855507ce17042b6857b03e210640bf800101de18747fc88168b830f9c2e086eb1e663fec3a988b58a7a1a52375c76f12ea066c37542d394c6299c16989a6915f434c40b48a99ff2394485c481798c200746a68c61159a35023fac3d507a602ac8d54673a076354a116cf33246619cc8f6822c8f4f40ec6494129902e2d6a089c12902251e8e63783008edf045c1fd8975068b35fc0d68c66825305ac094411381e603e42be81f10506210c14b829f04221e9c2bd856d022631bc3d8830082270c0c18a82a105061cf48dc81930fea0d14260813f1216453c08987a305863c2c8d3876f08420d741cf8393004a0d2c1ec88770f0625d471c8e1719f11e9e3d382af1c61224e161887da076357242bcd93035a31b2425ced50d7a1872421c8951f0920366608c6120ce34fa3ffc7ff101920b683c882d22c6272a416c2f305b22a1240bc313062a1a8a40aca8d155a0bb44e4480d84aa32140cf8cec8fff09540d681a118b11f368698191237200e41ed47b192b228341f28a0a8eef315c18045c187ce0b0c2e042cf859e26da3b8c09f00310dce35583728edf29c4539896714ce0f9440c476392ce0f9453846eba076373a372c24d04aa31dc0d68db88b83170481d8dd28c3b03a421a86a90c390d160bf873d000210dc354834487830e241e0461d8d621ae430e461f8ec609541268db68c2b1ac435c86bd0c390bd62c584d083870b7417a8a84800f187c2bb86150386001a30fc65b0c2b187c30a465b8386021a30fc5770a5e021a30ac52f000d18460088ada860b271c1f089c286031eb41804059860a2792005c00b0292016405380188b4f32446a280b518c1010e41c804280d701ac2d345d589fa024215fc61311910ab615f82ac8b5b184c308459f932a0b8451645758db6005400b86ad09fd156e6a88d4f0cce352a1f3c2e707cd14ce84e880d16a1117e3728a8a887f193c17f4007800e10fa1ddca0b1402263450484651031077e40a84d10c321dba003c08703ee4224003850908be0eec0c985b51e6a1cac0ef4007800e0ef4419845f0eed001e1de8015002e190c294845f0db620cc84487dd0b42021c0f886bf0a66131c2c68245227e156c00389f48ab715d43019156877714a400a80170c861b6c73e870f0b8638ec07583bb0c69077e36d8015002e4b6c31a849111c2156c0c9406980d2077c2a9455b83b21c9a29fc011105500ce270803302f112961b1925b00764a821fbcac724b5001e46080071169021e82b8086822f25645008a07022e28321bac3a50ba90c164ac807d13190ab62a7865a82cb28342ad8a0e810f1f740b29089010e0fdc2aa8b270c6e17ac2cf853f13d6278c368815d094a27bc4c4830505da11a41ba9113055a27a470682c713c11296077863709de3b64951821d094a151c7068ee702f90c164c489eb13c6057436880ef1db215544f7830508d20ab43a689e10a8e0b222cfc9bd0c6d) (ReplayFast.packedGroup 6 0xe2410d83fb0b3a1a6421083511eba0a64431842f1e66078415c4351815a0c64799882303a10a667ae886306b6175c00c41ff89e2174c27784e9097215e418491f901f634fc6a6876f18c22bec29e83508327013c2e983a309de13a425c84b501f6064c2bc8297053e0c2412281fe832703ec14782990326091463789f500b2040a2e9c4ef09d218da0ffc4f109de13a42bc91f903fe14f44fa45d189722bea2cfc1c5010d160674490630481157600a8017105d14ae8098ee88a0b1d7c65e44e782c2413a249c5a712c511460498e14887f0fac8f143c3832a001a0e9c53903a50efe249892286c72bc47928ade86a745dc1a9420b8416146201fc6d3020215ac01f435f842a4a5c0ed8302864740ec6b1430d8022015e02780568603141c7f142d3860203ec169430181f6356c81d8d5b233618b46178d9116f209543728d49077e09bc8a7803903a10b4e8c0917a859f019c10482bd809e0242156c02102f10a1e00e8e8084f328f44b183e51475072e01880ae838734940d68c5c83830d6430a417d989e06b464e416d875246b20b2ca8d13922a943508aac82bf19ac3a88d9c828f36543348d96828711e4156814c825313847b087f081eb162c1b140c185a6030417282ce81a7193c3c040d184de2cdc57d408f89ce37ea045c16b00820062038c68f087e1a5a02ac28b050e289a027c15f00e2015418b80e709fa022c02780e70dce0062045d11300ab01c4045805501e9022e038808f011503068af89ba813f0af4120408b80aa03bc038815f0a0a0154077807102be022c8988f130f2613f43b84089811244ac4ca408b853a01c41d183c3011603a414f83dd00aa027c085921308321cf43b582790edd022e14e80710746015404591f90143180c3b5408b802a027c02a807101820a7c1d083a301de022c00c83ef01e60f7414180a10a2e10b443986270c5e18b492d8913048a218c210915903260b1c3048b5102863d6c2c08a3d132a3d1451840a18786005405881c101a60c0439e852b02c9022617182ef13750156038801501a204a4027805502da082404480a1098a051a0b6c07102520154078804f01a2057c90c801505fe0c5447c84c5097a14c43fd412980e2023c068808702be034403891350a09034614e807101a24a2c0af80f309fa005404f80a306120bfc47e81290c124a6c913412981a201c41d180fb1fd10346038808f053a032e1848481013b0c2417f8b6d11f501c604e80ef112a01c40f88f85061a174c04e80ef013e08440378b61009240ea038c0cb01d2070c06580e91f0a0154186815f00e2034490985d10c6d032e0388f8500aa0c3404e80ef02be04a40738641101a05b4277875b019505b60af80ef064504a6186809d065201c47c28055061a174c04e80ef002a006409484ef1c1a05b484186030bfa47ac28c91e70a621cc40868ccb02f904a67c2801502be027c186809d00aa01c407880ef01a218dc0e5842d10260e7c4314071813a03bc094830d02be19042e9801900e2078c04e80ef02520c340af8f85064719044068055002a3bd431b842d048d04a6186809d065204a20e1c419251905b602a831900de223a094c16d013a03bc18685d300323e14078815f0c06070c0948148838701c40f1416d861a02747c2805502be1884078816d02921abc360831500921bd40be416d813a188418680ef013e203481f855d0d29032e4188f550195030e06181c313960b7c4db40c38b3e28fa04ec45100aa013c18680150186027400c84c502d6051e25e85311996221a061c0c302da1144191830d02be413c24786bd0d5e1b040a3857d06bd05b622880c30c562c9c0b6462b809e02748aa801882db030c04f815f02da0c6435e86af0d82051c1af888325a505b62288323091d030e59380c308a2013c191815f01a2027400c88b302da0fa2061c45106460c340618b6d0396123a228c30d23610dae8268d3a86472c9c83b8055009e0504186801506460dac29884bd09d22034037821505fd0dae2628613101a41841814323a0ee015418686370c060c0c3fd880c861b03ec14e809f002a41dc421816d02de03bc1f480a304290b563158625100909e641291f310d908d67fc8235118a445a0b2cded1baa31f41b58ddc829f0b544fa40d398aa27940b28dd718fe42c466e40cf80e2114419140cb9dfa0c3413c409f813e107c00a80cb00aa22ac31b40cb8196057c04f87bb01fd032e0af80cb013f057c07d814f01a62254077816d013a027c4598fe9019e023c3f9414f81f6053c077839d1085053e1cd84170836053c1ce80fb20ee210c0b691550fe70a741f4414f81f603cc0af816f21aa23f44158843112a1fcc0a748ff84de38ea47ec31502de0acc44a81d090db0a0c4718a2110320a7450e482b9ca621b2121c829048620aa47dc64f242d22ae27688aa8ff71fec4434411a152104485348f989fa0062455d1db06fd21764cb885c901b043c455476f8192203237ac76f0de91b966c8824f1a450bd62ac82f483ff1bac37281ff185d08be79a8197045d0186000806116e123de1248d1c91eb1214244848b155d23c66bf81ab1a6523be36d88c78bfa231a476c593235523ae2bb80a291d3227434a406f80de006230ac61522390b5e16b8a2a908b1b2c911474f908a1d3a258c13f0961190e26286428457152c115445580e2)) (q (ReplayFast.packedGroup 6 0x21ec2a58fbb08961f72037c29700de167a16bc0010a121f141b0406f904e00d4164863d1e1e47e414b82d700de107c69f44bf8e763eea037c001009e005c81d806f1eb50b2677a823f104e0a5c0278017059214342b2854109de1342164c2970c8a3b6431e8f0f23f20b2424886db0afe13c4277889d1a7e0b5c7ce42c99dea08fc31e8827052e12fc25b85430a8e0b2409f88550fba013c00b855b1edd191677a823f0c7a209c14b804f002e142427484d10f363eec3ee813f10aa112a31ecb27052e185c83083088c670a5c30b86dd2586107431a425b8002096a315c6b10fa9184600080f708d907a600081ed03d2208c05281d08c13058c42d45d5915e1a7a223c469088d16de1bb83da8b63000427486290c46149c2ac860110090d9685c8e5106c9044e822891f02250ba62c89045119907060e088d08113022450f8a6705d2269a2d3c04f12e91596456873e8ab7014c35a44f99afe13e46b2452b89c2136c6cc40b9812a02e2024c38507b500060248b9100021d3c57a90d50d762d4a024c41f0091149602783fa8457014c00c4049809200043a7822a8a2313647c140eb82d621642c980eb03010f5619d83d489bf327c05a8d8089af00ac92087e5099b069c26b44c5807a4772023c0b500361c0c3868047001239ca252cd2b113a1d6c37142258b120892251c7f512e90d560168354892700f43a6412789c2049a1a8c00106a108d60568234840f000410343578dae0d5a030c6b900c111ce17c8712821f043c33742e1809e0b82233c15d009e237a070c15b01c10df61c2837c862b141c25242c5862a0b1222ac8671c2110ae42887c6880300042ea43f7a10a1f6a1f4c295254d0f7e300921686eb180c90b43578c9a11ca1a1c5c5007a170a18cc28512d90c5e5388a6b0d8a0f844514313843247e2175d03d002a005c36a868f0bfe233a041c0830b8504a60948a1e85bb058c16e403f891a00fa16ec4010a32064c8f0418b9b7613440c582448393072416e8a4884433ad411042df84a23e7216bcd2b03563532168ca8b07ca2a320f0c2d10b321d04053813707a608140f091e885a3166410283d3053e47a20f0c4c510b504a64b3807d134d049e02e87f1024e14dc10181e108ce04a20d1c1a50fca068a151c1af1ddd096e1c6808684771f9c02b41f3849234a20bfc0b51d0501960de806522c905b60a2827d032d057e3918ab8829f051c4f7414b88d2229a0a3c55b02be051a0a0c4df068104e636d863481771c9c2c98e3a800300045c890d516a602ec5b0824f1f3a01265f980fb009102ee0278139017600041c88b9106861adc360814b0d5e05b41ce83a721c22dc43a08b7f0cce0f7a09cc6af02720e7425140bb8d821abc851803d00022e4436086af0b862e2c1ce8b6121aa00945a985cf049e02ec1d08b7e800300040a0814f170a2b2428e87e50791053e0a780fb16ad053e0a08283112d0506027862d211218b40a084bd062e3834360814b009205fc0a783d902362edc5d1824913e9053e18a83dd0c06053a0bfc6af027243c48f1414182fe08ec84e83171c1a000418a814116ae2ccc5a98b5b0546096c0f98a2482ff18b420f8b6104760c5c706817f02822b7c3c6870300020c5418983c901822b520a0d09d02820c4c1f4417f800205fc07d81bc8477066c0f8841f045740ec5b041df8c8a08ec7f941a185ae06845348a2305a229920d0c65d14360b7c1758a608247013c00b846d1171044e1e9822b07a903b6951821c8187068443f40618d5209c437a403d8a5e15dc00a803d039a01842b481130ae616e42d8801701f603dc00c846d106612f48e691f9061200d42928455009900f601e8015002e15a445d403d8b72021c0308569022615cc2db85b1002a11e42658653007a030c3d080ed05221a8c2ae85a70a7a259a061c03d00c215a408986530b7215cc00a881b01860c1c0868492807b01842d885b70996133457385b906ea00f2089c015002e23841ab40eda45e1844393403d80c216c42db8015002e15a42dc82e10aee03b445d84cd010e1fac1c792bb074a0ea401e811b0ddd00f62d88015002e148c274838d11a612ec17081130c7a03e401e41138b62005400b838d097616e495d83a91d4e4a4437b810d164e1572030c5770b7214bc5b885b7027215945bc85b1002a148c030811311aa1db424b839316fd044e61280ec80c32dc47d4814b07b2046c2158061092e2dfa030c39300c103b62838577010e189c2dc85b70b62048c07683a90a220e3c266811307ed048e283812281db141c2d88015002e15dc04386270d5a16dc263831903d218240768bf313ca27fc4f881c9166503b626385b1002a005c313862d0b7216dc27484cd03be03b40a2852b0e8118262d885b70a0e15dc043862d0b720fdc1cb8511099a14ae1c984208a231d3c5f989e486330c64295822d099a14422fcc1b50bf105ee272801d04a606a40bd42d589de0b522e9c0170f4512f602791e886030104180442f836e0dfe01a805685c347a41bf408580b638ac38487ed161a02141708ad686b743cc0e68e5f09350d4607c80f30ba90ab6015819f050d04b6096903c846b08d434c40c7818e126a0ffc68f03fe192c32488da85330fac867421ba3820d2a0ffc6330d1d078601090ab0559064e25b84b9097a13bc2788571009e174c0c981ff073e) (ReplayFast.packedGroup 6 0x65c7328e45027e04dc063800704b6189c25d8532832f10f4291852f06fe096c35881ed00de065a0eec43d0db60e8400a80170a52148c0e5852f0b6a07741f9828106d212ec00b836911a61a1c3a490cd1cfe065403784cb060e3d6c42e861f0d862772140c015039614bc29190cd1cfe0f0a0eec62d010e433473f41cb887a1b6c00a80170c861a0c2da81cb086217cc31186db05020e3421e868483971a0c2da852f011a0e2c1f683a1073a1b6c00a85e3085e39fc11d81cb164e209c0ee8635107619120eec43d0db6005400b85290c861d240f888e10c4e16b40ee82090d4640fc34a45e38a5e10f42f1868b0c2e189c347ce3b000d1a2e36d8015002e14a43218749029a1ab47de8685a5c6084a2f1c52f087a1b6c00a80170a52190c3a486850d5a18d42f18213045e0a4418145e3802a005c36d814d03b222ec2f184208d0b14a400a801711c207642d646838cde19ee21e86db095216fa337c015002e10f432186db0b7e163446b41ed8db6005400b85931e2a38c43568532825f04bc0f6464180620f6a2f0c8690e861882247c30310520c22135c5e1006e00620a5c26b0296260c2328984880b07c41a8872c862b101441a416382c61902009c01309da141c44f86db10424b6c06f86bf091e0fb418a427184e209dc0dd456f8d1619ec34483748acf0de444d4305860a252a2a1d03b18c51406275846d0a61126e00a801710b1122e1288d36817b02f47554489817a3f42098c0bd0261121e05e8718890b02f435242898d0619ec0a641ff8da607fa02ac28900de01544f1828513bd114632784fe858f15942b3856f118504b60968490851328744ee828900de286211fc57312e9024e8fc8015058608fc5558979138e2a2c51d807d0d963df404980971c2a2a5a11fc2c323f2005411f8469147e25f4547807d0da23df404980971c2a2a6a11fd1f9058626544dd89cb0d92119c422877d0e2a1144230830900de269c00a894b0b0226cc1639015047d114600a894b1fba3df422889c2887b00f421e83a308a510f636d843d09de005431683a3002e231a21ec3a3087700f425491dc886313ac24d84d08373141c0dc925a817b2dec21880bc8867042c5e844318912121421e8ade87ff06ac770421b915a13ac10d84d086db00740cf817886af0dfc3ef433d89de1a042b5850109a10c7e21888dd086502f65b1841f01790a6626c834a8437150c16b40bd843602f418f8299162e0ffc5c98399070a2c549238b088533086c1ce83fe84370a641ff80bd063e2e4c10d8aff17ea2fc4923838b17c1086e1b6829907fe0c7c10d8c49004a0d5c21d421b867a0c7c5c980250436310a19ecb93004a0cf2235c19d25bd0db614c802506d910ee1c58c1e8437138c10d436d9726138c05e831f162e2c5410dc21b08d50d5e872836c85330ffc05e83a115ed02f61ff8b930cde137414c802324960d2c34787890f9611ac05e8c17070e30da05ec299172619bc209802309ba0d2c3c487cb08d61e3439c87831c7239ac05e824f17a62e9c72385c905422c345a542998532105c14c869f0cde2e4c1ab8c17249e1ed43e4846b0732307a1abc38505331a7c5c9866f17c210ec34f8be10cde01dc18f8b93091612243428bf10cce11ac3e587ef0e662cec243829906ae0ddc2048ab0890f121c1bb840911e9121e0398551063e121c24484851e362adc55d8efb20351a1634f868488772fac5ed843a8d3f2e4c3378b630732122c58d879d0f962e02342c38717c119be18f8b8c88770e1c5f843d184062d0a18fc31f16c60f445c984e30d1e19bc57b43d1863e1a7c3378b93161210ec5f0433d89121214342431f8d3e19bc5c9839b07a20cf4924879d0f6e105c927831e8d3f0e241ff468fa4921e647c1443b89121214271802306961e0c3c4878f0f7a492421d8c1a8d0b10f4611466f87460ffa14dc667053519ae0ac91fc8cc30684695463f82a618fa329c8a11111192e46d8ed8843b15bc2b3821c8c930e4422b403f8376021a000c001007d191600087588247000409140ed800203b2119c001046501ae000806a818f000406342d580020b521dfc001077d1576000855c86b700041ad40f5800203d20a1c001028518f6000881685eb000417a4575800215d227fc00109fd002e000800a8be7000439545d7800217ca2d7c00110091536000854c8b170004330456580021a122acc0010b5d0876000821c8a8300043fb450d80021bc2280c0010b1513f600085588997000428044c9800213f224dc0010995123e00084c8891b000424d44798002123a236c0010919113e0008478888b00042364415800211121c6c00108290da6000838c86c300041b442d780020d820e8c00103a10536000814c829300040a440dd81ba28f211fca2d00fa26da06ec07d13910036000800c80df037477a806f0eb608fc16b42c9800206dc12384ff089e10b211fc63d1e1e01bc0d08ef51c8e0a5c12c889d1a5635446a384e50b9a17d4404880b0f161d9c39c828d02f6066c63082e11a7e0094611406f8c7a3c3c4138297009e47e4164806f047e0b5c0db844b05c222742eb80910c421a5216bc2970c6d08fe03782970c6e3bd411f8297009e005c16b88db010d0b5e037863d052e185c32b882104b61f740c484be80df3bd411f863d104e0a5c02780170c0a01bc28482d709a2)))) (q (q (ReplayFast.packedGroup 6 0xe6c0b792390b4d05be1cd8d44823b03ec077811d043a0e3c1cd84f105c2001445f85b1109d047601e839b09e203bc477839b087502ee1cd802080cf00dc320404986760122030c0e9032e10da028c06f1c1900ce0db8204804302ec02883a9017601440308d21083e360c1d280331afe136c20b8d790b9a008439a87e10be2197416a86368043325c01080bb00a2107c6c18033036a35fc33b8e87164234cc2e081f104c6151c15881e880c302ec0288033036a35fc14a84db049e422c4058739217e00841d48c9680a300cc0da8d7f09b636040b78d8300c2348408e908b1016200c39c87e30fe22eec0bb8afd192e319c1328fd72332359425e8d4500ce01445694061806605bc31b8061006635fc0b78d831b0202ec20d8d7d082e35e42e6834d10061f8c40587390c6e3b1c5a184cd1a8a46645fc8cc482df107c05dc033036a355c81d80bb02de35f46ab803315be1e143f187890fc200940da8d7f16de15540c18d83080213d427b84af0a3e199432f8488830705bc6ab8033036a3e740c182591a4209346a2868905a909660c18d57006635fc56f87850fc6120c28e8cc4830713bc6ab8033036a3e7456f87850fc600946bf84db1a6606941ff824904a2113c662851f09e613e46908d4502d616842ee827b0f5e0b220b7cd5700662b7c3c68739004a35fc0c18d330cee05ba0c1c0331afe06d46ab8adf0f0a1f8c81d81f1030614746628f9d01f6319c20e8d83023a17043318afb0d1a168443241b5868a03ec47841839aae40ec05dcfd723321cb41678d4480c303ec633403380c235e40198d7d017634cc0c181b51b061734272817b0bea319c404812f0f162b7c6ab41b5806610746be418384a605be20e8d82817700cc6be841d01f6060c6ab816f18ce04742e090b1198a06d41378bf90ba202ec19a41838066106c6be416f806635f420d80331afa01846bc841d1b06173407d8c672352355a019c29b0c5a0a6c27580331aae0094699818318ce232c2678adf2076092412890b10f1a34846a28cc50e0605bc2ee8e0d0eb62cfc13b83d3056a466431482f4830734cc14d84eb00c235e46bd82db049209446908d450bba383459f842b04b239442258bd1198a0f3c0c18d6485b7013c0198d57185e0b6c3968fd723322b4c6a242db807a0a6c27580331aae109c7ce429b80c200cc2308420806701846bc8d7b006600f420f8d83025e1734633801d02f634cc2fc8cc51d4e00ac30c8d650a420b6a0bdc4e504a642440bd403380660a5620f8d82806736040308d790b9a00cc404834c80671e540308d791b02199c2f5812f18ce0ce4699801d052a168400a852f0e1e101401985571d4e047413781810ae90a560308d790bd604bc63383391a6635ec2fc8cc505b6359414f889e825f13b40278005025e005c42788be80c3104c6be80611b020a54699829b0832360c33384ab10121e2c7d984171aad0a6e129843c852b104c03084191b0603ec20b8c67003a35f46c086671aae2b7c3c687890f0e1ce43f087ed1cf60a6c1988d451a42172467c406189d200f4236841901f6105c21a8d5701463a9c7ce811d0b82179c1228061052a0e32236c4171aae00f427484271a66113e96f843d8832360a213c19b066a0f3a1e9c3d318cd10067f78d5687a71bb46b2400d8bfe00341c483eb0af2005c45883db0156182c00b8018801b1a2434086790af215ac1dc801702260d942ff84d1001a218444d846d027e0e3c1cb8ee7230e34fc6a08c911a9a3304437851086cb1a247d8429987820f620d2c1a51fda0a62119c23300310b5614f82d4864315dc20042d5964e48e42aa828306ca17ac16a8a0b1402283c190898c85ab0b541b2803d0fbe120c2628ef503010d9621d82d5809e0b54051841f053a1872178c7df09460d1216ac36505aa219491c804f07a609e43b182f10a7a05c412282930f610bc617782f113950f4e6a285c1118229d21b2c29d06110b26464842b06c909ae233853b137d08be1278d26843b107c31b4205806a0cd40078f6a83e7094c0f9420187220e74276867103b308143a080170675053e34b814e82db3fe40dd41438ce20f4a097c01709da00141198379109e09ac5e885d2814b029400c400f8b26005400b86db001e14bc01e85230a5239f400381430d7e04bc30b84910d5a153c79a8e6502da0b2410a808682872c9c00785230a52005400b859306d2234c31386ad0c5a162c01e8e7d000e1b6c0ec855d034218846488d51028600842d281c71a3639942278abc828718846488d5119e200842d281431a3507660078015002e164c31386ad0b1600f473e8007256904be00785290a4614bc2c98015002e08bc2f992db0402076411d812e801f005400b86db1e2a003c2b48492801f003c36d8f15002a005c2b885590ad22042007c6db002a005c78a84f30b2608748ee85a1164e109c8fc8309073634fc0078d4c886327cc4fd89571e5227da217c2ed10d50f0e027801684b7013c4b1412f8db614a4291825b045e18ac2a7812e843b087437e438d877e13a489c8564860f141c23685b70e8d0bae311854d08610a062b988010c0e0baa08bc04f002e1854283811683db1b5c79841dd90ea06420e5c04f0f61065e02780171d5a00dc0e68018818f067c6384007818e001c33740c78cf6001e0e586db002a005c29785b503ba) (q (ReplayFast.packedGroup 6 0x14bc003812d001e162c06f868e81fb3fc411340f5904218d496d81011df5033e23982f9009a0caa02cc63d0de9013614f883f009a03ec02c40a3806e03d2026c04d0176029c010404d809a0f7402785710ad2028c00b86db118e2042026c0a307ba013c4ba87b1009a0992051c3dd009e13a401e8975028601361c788eb07ba013492e804f0f6225d413c87df01460ee43fa8393019e25d41ee8035052e0772067caed02fa1bac8c08857068e125c42340a38fbe0f741cb83ab0146033c0b3847f05ba43348f5849d0329033e1ee804f05e1013647583dd077e01342e5847f009e044c4ba40a380ae03f4027837f072e0e8c1d5874b093e1f7c08d8020809b13a48cb803d0b9621cc21a91950146248c5938613014e0da423f867f0c9e19f401091871a9601346a48397092e115451d40c987c639d201cc875007101662bb80c90b66013c01e80f901e60c84593801701120a7c02c82c70611016664885bd00b103262b9829f05aa1184370803d164e0a0c02783e7019215dc1848c55072646dc067811a819315dc01e806f0db606042e24039832200e408e40a7814e08b41c483a3009e032406f8297107e04dc3ef40c9814e013c4758193045a2c9c0b584350c4e0e3404480c882d7029c475822d07121f7c41f806f026f1f341fd40a7845a0e8c0e6856d0af6063c05387df01be465c027883f05d1029e11681cd0ada15ec0c7816b066a230c95186390dba013c1fd83c1027e04dc053844503ed063e2e5818f0fbd08b61cf822d258608aa116c22d039a15f45068b2707d60fbc17142e983ee0f02171ca0112b2282c5078f8f131907361c483a3010e037c027883f2546005c0e6822700ce0062116c8eb03260a0c50683dd164e1554500822d140e161c8dd898c845b28341c483dd0aaa0fac505815d1e8216244f886991e66404c11683590f21050e2e5814285b742bc3ee8540831f434c39e8ff9031e3942165c8b107822182115c04f044d082e0278762821f18b4275852f05b6188c31484fd0b5e1c1c171804f002e236c2ec820b1d72005c181810f0455082e29782db0c52188c27e804f002e236c2ec862d09d60b8c383820b05963ae418142cb8fba0b2a171c6290a4e188c27e80ef0c5a13ac35f416d97a205b216dc52f0afa1a2407785b085770aec65f40a987b20e2c1ed40a585b63dec05480a485b7165c410859b11ad0b2617b8f0e844712dc2638545113507ee29790d303f505be10c816f100d078600a8017007a085c96481e10daa392c37b80210b6a162a0f0d2c9007a085c4ca8283002a078401082230dee16441b441e1964e0f740f042c5802a005c31386ac842f18847ad81f1042e003c5704217842e3d6a160c04f1c850aee69788811a590ad632886550c9509b61dc90e2835f06bc0d3826c82c71f740fb81628537398c3e18f66852b11d4802427f809e0d420b8c11b062e05c437b4247848e09fa13ec0170676089a102c2e505c626520ccc199040909ee12a8e0a820f0b6408340b987ca02e20fdc52f05d1054e301869a823f01f40a9811e831705ac0c5408583f602120ccc00f033109de027835a84e7005c1ee897506ee3fec13984b5069e0eb41d7857b04ee1acc22b90cd1fe909de1bb925f23f604fc3ae427386ee103446442658fea1f7a0d2c4d90349098e18c896e848f3bf430d82468477116422b813d2041089e1fd89750041085e2a5854f06d107ce282824f041901ee0f9807a840b14bc0e2414984e6089c0a44141805a05020fcc6b10fd213fc13e41b1802e0734308414d859a0c4a06fc0c5009e037c36e83fb0c5e18a4354842d05c203dc0d880610299037e79780c5085a013c1fd81f901f6013c00b88210c6a037c19d850f029a0f6a0fcc0c5009e0fec43982e1002e1814316850111ae180c89c91db06760f0418382a108f20aec1608f0f042e07e410240cf879a4952062c52f00ae013c07b8415007a073417085230db6005c11d80cf0c460bac2a685910b6a0312067c04f0a5e033c78780fb00ae08ec01a8827007a14a436d801725b6033441086910aa207e410b82c500aa1982067c04f0a5e03ec02b80f7082a08ec01a882723d203c4909803d0a52148c36d8017229e1afc1bc8549019e0bac1be85e88477013c2978057006203dc20a803d01f60b842948523002e0ec42da823b0de620ec16b88c30b5a11e400b8b270a1a095c3cb91f90bc223a20d8c0fb00ae06c446c8066836310b4439804f00ae00c423c8035039a03ec02285a707f6031427483af090215fc59381f1104e145c20e824504c610c461781b11b7d098e0f9851a84b3184c29185148467457400b83d4840b015476f414d870a0e1c1bb886282031b4c080814c80e301c41844049802e01241fd41e98bfa22c416b41e1947e28ec2238a30836b1b2c7d1881c832f122c6a5416f8d560cb2083c1072039047686991b907b1001607d811d000a087208ec16f073a0e640cb838500ce0fac08e8d4b01de188410c841f082e1dac2e3885c832f03bc1a785950d56107c427881082df03bc0b7819707221d2c35c84171daa142c3a9419782de03bc1c888be8307013c13c416f82de03bc0c182e1097a1e942fb418382de03bc0bbc053046505be08a811d82de04741c7839b01de0784479910f215e0f5203ac33b00ea1d044689129116105be08e8577074a) (ReplayFast.packedGroup 6 0x2e5e880f1251a013c8f480fb17a206dc87e803701ee0ca40788507212e03bc00c833b00161044103806b0ab636c40868211230e105c34a400597a2141c84b80ef09d600cc00284c70bb6212a002c4eb0c5a001407784d111620b5c32b8d2b1a7e3304252819d1f39025e021800080eb013c03a4009803a02d4004817e810712040418280802b25f401e80150db6025c01091e31c961b7a04bc3dd07e62aac04b80a305862062051c0430146283a04bc3dd0086283c1f68a9b07e62aac261809701470a2c53a40979542025c0ac830b064a2064335877d08c21ea44e581190262087c07183c514fa0d9c77a840f25c101e66b086691ac5010e14f8198800329cc4e480a300f202c400082f3155a11cc1b285aa8003010c0009057239e01e46a540b18086000482b91cf139201e454182d91a95010e00089c920ae2aa40ab91cf0146013c4bd804301ba0bf417b8aad15064094051804f12f6010c06e8a7305ee2a0c11b8239065e29ea021c00120ae473c03c8043147a02c464d404394e6415c554804f12f6000455289c9059a2b3c38f8e231fba2a6438d87c10ed2028c0b091cf00f2010c55680cf1506191c52481c9020e3a3c7b981c714b629ec11b8367051e398411a404380022a944e482cd20ae2aa45678eb10fa21c6c3e080a302c2055c03c86c920b239747b383dd0aaa0d9c02183ac8163000455289c9059a415c5548077159e1c6c3b4804f12f6028c17e82f7155a2a0c53986c90c7e093c74740a3a0ae2aa454686d1009e25ec0008aa5139204248e7823d147a049405180790afa02c4539807705ca47fc7a6877d07ba1dcc1db83b302720012051c0a3024904e617d83671ee62a0a092c125000201dc0b24125a0ae2aa40008aa5155a118c546815d00f2272440a829b1c123d341b385550e89028e027897b20ae2aa454680790002028c4e491cf14e60b9441b8f4c8163028c82b80790002473c64d40a3809e25ec82b8aa9151a1b440008aa500ee27248e78109047a33a451e8a830c0615f40654079809e415c554897b02b6120455686c908c2000455289c902122c9c5468165102a08f414d80791c1206d47a6853709ba0f84734879f06e10006000846f2585000609c80b1044e11d40008aad02722aa40928f5d13923da45414001827204940108001151a1b643268f51029a050c09f8477027202c447383fb081a0ddc4588bbf07b6102405187dc829b01340a94143827202c47138226800304e409280008273013c4bd4125816211d41394105807a482414c40ed999a333c3338cc880eb00f403a40e59416280431d87ad1e99024640f8d3080cb07c40328091037a09da032c0910d0600f470881f100de1b6c048803d207a01941fb4091818a00540f8801680cb00f4306852f207a0192030c0f700c1005e10380908003013c00b8a7313922aa41728f4d08c211a48e78aad0c9a1b4c1ba8f51009a00042b580ec817b013c4b34093812a121405e875704ba1be2006c04f001900f6026803d01260f74229409380420e7c2b985bb1e622c9c2bb91f901260c246a54075802e0f74278804d01ca4b1411f838f0ad601d40a186d30a4e1afa03ac3dd01ca4b141c7823f002e0f541ee80e5258a08fc1c783d70afa0ea400b84f1020a1d2c03a410589e2005c07283dd258a15ac11f838f07ae04142be804d0cb5041628988a908163fe2072d25d01ca4974278838f0ada25d400b83dd009a0cec3a086ab0b321afa072c27909e20e3c0f88865002e0f744648974809318b41de401380860584099815108364b0c027801701f2107c31b882125b6145c20b80f50216116c07283dd07f601247fc8013058604148ea812512f22a2c55486cf06a61124084901314bd04964a789d7137e27543298353132a17544d04105889a12643e887d91d621dfc082894b07ce47fc4dd4105824a0412097c2f304cd04961f38e6322fe2a22082c3e7031d039602180f9083e18dc20b810b009e005c41080210a061e8c00980f902da18da04fc94b12de25f414d89768087039414f841b2586013c00b841f024a010c44f80490f460412021c0e5009a106c20f80430d2e105c07d829f053a4b0c0278871013e0e74324812f0041027e02686970432053431085bd029d010e072829d0836013420f804310e2485c20b889901f60a7c141809f1dea4b0c027812f00420fec1c287cd0fbe0eea097c7b10586215a021c0e5053e107c09280fb053a013420d92c3009e005c31785f9113e01c413e80490e4a010a092d1c90951027e04f80e588364b0c027841f082e18dc410810b01ca012428382da81cb107c0278017004204bc4ba80ff01ca0dea04fc191052e09041508245053e03ec026841b2586013c13e842d03a204e404f8d17032a0494010419587f60e14407419188360a5c12285e5009a013c00b84c1098e0f7c2c092c30585049642b87b08243090c10a81db04810416281802081a7048409281051ce5032e17d80d28143032c050418f9e9a2a3a0c0c1a709ad04e60e88297229d01d603a833b1fce079c0f281c08027227c00982bf027103d636980f482fb09cc161416b848a01ea0b3c1310eaa08920aac8bd06c104de1d092c280130024040412d82b205544a8411d83520b7a041c5730202005400b86d50b8616342c7860102021b5404141018b7216d400a80170daa))) (q (q (ReplayFast.packedGroup 6 0x10d4666819f007a349c85f87b901ad00f613991e3154500b657980db03661cba015c0131ac1007e6b0801f1b3a138c19b401f805a007c6c786ed06821bec25386e92132109420c8d88802b2fe46664011805621041a08d60801f0ee415d4007964e1b6c003810b0b1a163c35c80070db605fc3184007801e14a400380c5002a16d4021858d0b2600f4008811500ca02fc0e84011893616342c9801100424b24003803d022a21a41c181a1042a3a6c865404380864b242da8021023616342c98007007a0ef40b880eb0a7e01b200ac007018a010c00a80870aba078200ac0af0202001c01e8219002a0b141814015802a02bc08080070a521b6c01e8257019900560038236801f1b6c08740078086003c25e837f0db6001c12c868307fa14a407d81b4801f001c00786e1164e01e400a80430d063dac04881c1041238ec13781fb0042020c03b825d03ce098c350865902a101e600780910d0600f410b80150122010c3418e3b04de07ec010862d010600f40f0816f00f21b8412e4079828e0e9c45a807905ce30ba00acb270dc20084341808300ee010c01e8015010a046c5008201052a26343508a08810b020c00a813701221a0c316803d041a02141d386c301da199c063408581221a0c316820d010600f42d0808f055600941a5878d0f0e1c0c3f6830903e208240428667103e157c361839519ed00565478aab0da2005209bc0910d06020c1f38c61007a085c6a78cc109c20ab2057c6db0685024600386db0872001c36d85290a460ff40da406d808623b2032c06d015d00c662f803100ae07040f8837f02ba1f7c81d403198be04dc0028c5f02ba05b401280310b4201941c580911a7500c673f8031097a149405486b3017620820b6c0df18bd04de09b80de82cf02341af415d82ba34b20b2c19b04d60d5a0aecc5f04d60872042cc710792333202dd2c308264a32025c53900b6006c025833f0df61bfc71c84b3010a077c0e941458c06008c3b540e181c2126209fc62d007d016602c84fe820b1a9c082411780220632089c03d0a31043e01e8e4a821700f42df41058d6607e207ac1e5097d02ee27581e88163038c0d740a78622097c130816680eb065423380b1045901860268db080a70dcc2288692804720fc002400d86ee076a002c053001a00f48f5802300c2248c2a3822b1e66013459384e90a6201bc85c8309000a00fa030c00d00a600f40118923045601d443291eb043613a411a823f073e051405d921310c5008e0118053007a00348f5804d0456029c27785191e6603d428790af00de459403040f580a601342cf40a7809a18da011c053007a08ac03a8023074607040e64023807a029c1158053001a01340118113044615fc26984ef03ea0aa4680824b004a0d2c3c687390ced008e01e822b0772014c006839f071203d46c98c9b1ae6357426c802306961e0c3c790c319fe064c28c40f580a6003401e839f045621948f582c3032602ee01e823f027e0592053c053132a014c01e8183147a00342aa8a3f04b628ec115815b08d2041479c8589142d01d603a80ba813f0b4408c400d80a600f4026822b090203d401e85fb0cf2089c006406784d221f2029c03d009a08ac2b6857b013e019c0d8810f00a6208405383890322063a053c03d039208aa033c04d0c6e107c02692a3007a08ac03380a707260762053c067004200f42bd856d02ba013431c822b200e00f42be81f1009a05f44498d93035634da033c04d25463b6404f803d0afa08ac0f8839f0712029c033819b03ba224a04fc03d0afa08ac593804d03ee004c08b86372546090c04f80a7083206f40858ff8813f00f411580210e82497c1b3839707260b0c41b809e822f00f4115804d03ee06c40878821048615ec2b6811702d909e6008818a836313a401e804d0b9610b4115823f027e06c40fb41058b3a02b40824277a52e22ca139c88d25c108de01e86430be60852005c00b046d09ae170852f0025063e08b818f17a2447c1ed42658622025424340b182b202c2027d03b1ac100560278014820b013c082409f809e027a131c04f0609097602786de825b013c096417d809e05f2121c04f0531088e1e182228077013c01d40fd809e03f211fc04f07860b2a11ec3c307e102961e180a481eb0f0c07a423987860ad20b8c04f02e104a60278128846f013c1314177878605da0d8c04f036108d61e1856683d30f0c0f4422d809e09aa066c3c30199052e027814a802f013c00b421b8786086a113c3c3067907fe1e181fe843f0f0c3084211878618220f3c04f08bd07961e186b483bb0f0c3d541db8786171a0e6c3c30ea507261e1837a8237013c08d40bf878602fa0e0c04f219906de1e18716836b0f0c35f41a7809e140a0d0c04f0ded066602790f2832b013c29d419187860cea0c7c3c311b505fe1e188d682cb0f0c1c0415d8786230a0abc04f091905561e188b082a3013c610414f878611120a6c3c3107102be02780ae8287013c4b540198786006209cc04f12c104961e184d08233013c4b74107809e25f2077c04f12ed03760278964819f013c4bc40b5809e251a058c04f129d028e0278972806f013c4b440339a5a06a4631400b80020b441f2828514f100160de803701de425c283800b09d63c3c15f862902aa10cc2ed84d11162175c2a684fd0aa6084c32b81a10009) (ReplayFast.packedGroup 6 0x2d40158853135101865938a6680b74974030403f8b12025418880a7012500f678786a2804b009401181f1007a1882012c1f1004a09fc16782bd0332018c23c803f010e066c0118009233a01bc009820f0d8e0504380402583e201f41fc807d00ee07c40418025109a020c59386d3083601c2012c07d0106002403b8e0f09ba384432e81f1004a0d2c3c487e10be2173c02d90bb259a01f40328083800a1a340f6407d8046188203bc1f100ee1884086800509de4b140894077964e07c45b6405b84063232025c0e900b5007e083808d008a000400f89d9139601f45938082803f125400284610586007c0468045020e00041f28077016e388c3bd804b02c22a3c1f3903680970234230804b092a0b0c050810700020f940228077016e1c4475889cb02b6132453a814f164e0b9c8b940a1827a04d40a6815704724032025c04b014229f2046c04b14fa023405180a194ea118424a89cb0586130c0508aa08147023423084950fba0b0c00e83771eda117420c92da803f004c1db801f07690286071810700020a0c14e8a8f1d260f1c3bc8a9b0ec23d748a48a84811b041c0ad800107ca48fc3e98e230fa23ac436689cb023e28fc04182c91e1e2a14166871c810728fc00086cd020e0f940ad8495122e2a3c7a682cd0d46020c0708a5c80971254083800107ca3bd44e5804b154e02845478013011a028c1f38f4c814700142308273107a007e1bb801e811b3bd4547882700de0004366810707ca01dc1f3808d1efe217c52e40a1852e139a025c001020e11940258eb305de29d2025c10700020f94366916b0f9e1da424a8917147e00a452e801d0b3a02b47998f7b038e2a144168f7480530f94366916b0fa61fe471187cf0ed23ad43ec810908ca056c2c4809504ca089476880b902d23a7c8408fe1005213ec26a804a813f18bc7998f2f0039001e003809e8017001c0054001800e0002048c007034d0216003812c8107001c07e4079800e28f2036c007030501ae003815e80c3001c105405d800e10d202bc0070395014e003842c80a3001c226404f800e4492021c0070b4d00b600385308057001c4d740278c5a0134015841f1bf2010c07980f901f6132400c8027005a022c3ef82870a8500b6316804d0056107c6fc8043005a013c3398d69035a3192015c41d083e01341db841f00a603ec5768051090618b40268df908321074015800900ae066c452405790fa1e9c81d81790e5e1ecc6ac8d1d024e42546aa84230795014e316841f005603ec0268df90fbe40ec63182ad1985014607d862d009a107c6fc802b15da00240168ec90f1a1ce40278c9518ca0f446b4404f883e0b4c316804d1bf2106402887290eee013c6c34051883e0b4c20c862d18d2150c027c3630fbe120c0e1402d9abe318c3948d528057189407980f9009a07c4708862100d619d414482b9061100563108219040a2654179802d164e00ac00a4041a58a00140204013800e004a020cb27014100ae015876a805b328412a8c908057001403086d708fa014a00fc0070a490076003822a802b028c519807d1381004613d853d001b09346944009800e00ac00380111a7600346ce800918e20054275801d033a0fd4666401da076073c0f880511a4d00560088d3b001a3674012800918e236641b581a520a2333481d8251049200d40f88d4f1a4e15bc459805d00c643bc23c4011801203ec638400d801231c400680fb1a750036006846b199900360048c7101f634ec01a92df0336015a004c045001a00240e28d3b0a5600746cc81a30546167c6668d6b0082434c95181d68013007c64f800d0a56007402291b31b32004400a8b4324ce030c448872f0e6e35ac66684ad0f1e1c2c0048021070a35d41369232802b00346cc80151b3a004400f8c9f008a46cc3108e11082e362402783851aea0e646ca8443005a349c5fc8273037e2822027c0151b3a007c3108e11001a366464f84df030233345fc822f0179005620f8011803e003402291b31ac2013c0f886211c2200546ce8011199a01b415b8079010a020c20e8d94810b0adc07c8148810701746938869083235d406a8d8880f312c40e8406d801a01148d9801f009e00546ce8e1103e23b948324011801a01148d980111b310176445875a802b358456f87850fc6007c00680452366013c70886211f3a366411784cd0029007e00680452366007c02781f10086167a00fcd8f001a0874006839d00420e9c6ca84971b32010c5a187370f7e1102006c05d1a7600346b08045035204747ce801f009e353c12482531ad607c46938d9d027e38342ee84eb246609d4082815505ad01763168d9d00ba07c40218c9f00da08bc094406d80861884032c1f111160bfc148824080bb001c0068d6115be1e3439c862d011e3674875836d045e33342e88434808707c413f403d85823d6a006c0071b1e13b428b80451712000420f8417083636746c48d950b9a00f464f804307ba0e142d48d750ffa017422180650a4a0ee41b7800d0f3a2a8c07787b702b602cc201840708520364098400d801a116408881b7015604f44894065882e362420d8d951b1e00f402183851aea110c1f581b923de35ac18f8133084a116454e40438042137c24b91e3019d00f6003841f1b3a13b420b8d890b9a106c6ca8d8f07220e746ba8021003a05ec22184971a76)) (q (ReplayFast.packedGroup 6 0x40ec014801a800b00946174003800a009403c80090032002c0098517004e0a0c000801b04fe05cc081800d000e0d741a4878d0e1a00441ee801500563d1403f815900050056009800106ba003c02f83490f061e3c374833309c200942c385830b0a239458d8e0306aa21dc2f683011ad900460028009004a004c013800100360d7413f8103001e017c1a4878d008e0082005c0270002003c0e185a3049e006a002c027000a0004008801a800b006400282090036009c000800f00be06b400a8007052e007404f8e3a800b0a7400240078002003c0f94005842a071c01380010036040c00c8173001e017c0d6801306ba05d41a587870fda1e34386819f059a0a0c0128007005e075400f80050eea002c110402f800e009c000801b0206003c02f801300120a0c01282cd003e0c0c3be865d258a1c842b0856300ea14d403f83dd168a0edc23080d28033004c00d8027003100ae5938006803b0074012819b2076006c0098029800234741248d2c803b004c013801b03360066012800120760d7200ac0010051003600082550019000600980008017025404c808080030074013801d0002002c00c80330035002e00d8001001e002c2de82550b45002e00a802513ca000400d801d009a023c012802b042607545f2800a802b0074026801b004a00ac000800f033606fc0c3827704fe0054442401d803600ac000800f00460074043821303aa1d6c44e402b805e006c0158001006218b447f8033804a003c01982551ac6083481d4033804a003c2f74031803600bc015804d001213840128001004e0344005c00b04aa003c3ff903b0061002e0078c6118aa40ec005403199020ab4672402f853e00ae0028001001e006c00e889d0652001c70680870046058c109841d028a10640e3802b032e00bc0a5806b051640d200ec001001e07140dd8509003a17742758245024a09c40c480f50eb50076000889d0035002e1568cd4800300740058001229e0abc0e8401d8016000412082b11c1a003c0fb88211c61002e000801d048a453c00581d104fe008c0208191091e013c193805880170074000914f1d123834011812103a206442108063007611ec005401d80020914706801d00a618da00ec001048a12e42638e8904823834011800f037642e413c823d0422108400581210082123a005c395074208cc021802080030a5c00e8023001e021c00080e701fe045c11887d7116608a49524001801e00740438e9102c601d40038005059a4a9c018851700160d4c00040318276015c072401d801e0a4c0dd8185001e0fa4748800f038a14b40dd8275020a09c40c4802306120c0c24788b30316058c0348595003900b6275802c8033174402e40178066003e00c8031004e005c012800f083e40ec01b40178062106420e875b20c6008c0138019006a005c10380f70426471c09140358062107c01180270032009400d800f062a094444240318032006c07d889c805321e46cd4019802603ec00c80250036003c81d88f71069006601180250036003c0788019061a081c18a825300620c8a00cc0f70032048c01a8028806f006c022815d04a209246d64031804605dc0f1400f83360dfc07d819b004a059400787df01be0f3c0118031042a478c03640318fbe066c06f85df079e0edc1d880730062404c2388042806307ac0f78705043d007e18e8fa50109003e00f819b008a12f41bf816501f600c40078020803f066c009837f1092009459392e7000d003e0078090800b2c9c528803d092a001401c831b004a037450b899f1f1e007c30180cb01823b042328036807b415c52c40398072025c4f8403983362c9c06e80010072001c4f88a59258a297401e899f1cc60bb43bc876123c610fc025863307ba483452a8a4f1e8a183c058403d807229649628a5d000e0564000899f1cc61df438a80c9087e294a01cc001133e001c4f880390516006a01cc00701ba0f942178495000a20642328a5d006f054c52b402f804a019a005cb270122008c0fb800b1dea209c30b80e7020a418405d848f02ce208404580a88017006c0f8809107ba478c005805300ae00e4024816a80170f748f180130336002c41a4029856600a2015d0630b02432c11d4029848e0902003d057000e00bc015802900a2006c544801f025e26ea017c9bb023200ac0149057003a400400f84690002015453f402ba0ae00ac0149057000e00040a282cd0d9a099c4dd402b800a054c5444029a0ae2a2a00dd057003600fc02d8a71000a00a405a814502a647941668037061e299a014c01b0286016c53880b5085e018200dc01b007a00040128a71000a01944d38a4d116e00a200dc00114e22c9c533801b1f1e007a00dc03d164e299c538815b00021b3402d899d136200bc8ff84a10d46006c33684610136420434e87fd0f5200aa01ecb27007900ae1b38377005500f60008a67007a29c400289a71f1e119400f806582a629ba01eca710002016c5938a671d82206414182cd028a00fc052803c80ab3b343e88eb102b604aa01fc0610002009409c831b14e200fc0448ec0807f118401f8025000a0a7c471860303fd00fe18d802500b629c400280551032118404e802500b629c418d805510320514471401ba47e1f3c75a85891e7227343668bcf02d23a7c76886f9003607f415282a7007e0a343b28b028057) (ReplayFast.packedGroup 1 0x8c001801d0002003c003813b077a004c00b800900f60012004c5090059001e01280130006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25719 : (runProg 6 (evenMask 217) (s25719,get4 s25719 0) p25719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  intro h18 h24 h36 h74 h76 h82 h88 h90 h100 h102 h106 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u124 (R u106 (R u76 Z2284 76) 106) 124)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s25719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3842,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z1094 18),(R (R Z5258 u36 36) u100 100),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2099,Z6574,Z2099,Z2099⟩,⟨(R u124 Z3002 124),Z7807,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R Z270 u38 38),Z4202,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1393,Z5662,Z1393,Z1393⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6847,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3214⟩,⟨⟨Z618,Z4550,Z618,Z618⟩,⟨(R Z1548 u90 90),Z6064,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2610 49),(R (R Z7408 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3357⟩,⟨⟨Z922,Z4894,Z922,Z922⟩,⟨Z1911,(R (R Z6387 u24 24) u88 88),Z1911,Z1911⟩,⟨Z2806,(R (R Z7550 u24 24) u88 88),Z2806,Z2806⟩,Z3620⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3881,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1150 u24 24),(R Z5336 u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6616,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u79 Z334 79),Z4282,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1447,(R (R Z5778 u36 36) u100 100),Z1447,Z1447⟩,⟨(R Z2503 u108 108),(R (R Z6958 u24 24) u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u63 Z3240 63)⟩,⟨⟨(R Z694 u10 10),Z4634,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1629,Z6252,Z1629,Z1629⟩,⟨(R (R Z2673 u36 36) u60 60),(R (R Z7494 u24 24) u88 88),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3456⟩,⟨⟨(R u18 Z974 18),(R Z5098 u78 78),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u102 Z1965 102),Z6420,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2859,Z7568,Z2859,Z2859⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4010 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1282 u73 73) u90 90),Z5404,(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨(R (R (R (R Z2268 u12 12) u36 36) u42 42) u60 60),(R Z6676 u108 108),(R (R (R (R Z2268 u12 12) u36 36) u42 42) u60 60),(R (R (R (R Z2268 u12 12) u36 36) u42 42) u60 60)⟩,(R u63 Z3128 63)⟩,⟨⟨Z383,(R Z4410 u90 90),Z383,Z383⟩,⟨Z1493,Z5910,Z1493,Z1493⟩,⟨(R u113 Z2531 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z749 79),Z4718,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6316,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),(R (R Z7513 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3506⟩,⟨⟨(R Z1020 u82 82),(R Z5147 u78 78),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z1989,Z6492,Z1989,Z1989⟩,⟨(R Z2908 u88 88),Z7646,(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4142 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1351,(R Z5521 u90 90),Z1351,Z1351⟩,⟨Z2348,(R (R Z6795 u24 24) u88 88),Z2348,Z2348⟩,Z3184⟩,⟨⟨(R u15 Z524 15),Z4468,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1510,Z6004,Z1510,Z1510⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7355,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4785 u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1814 u100 100),(R (R Z6362 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2777 u38 38),(R (R Z7529 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3575⟩,⟨⟨Z1063,Z5196,Z1063,Z1063⟩,⟨Z2039,Z6539,Z2039,Z2039⟩,⟨(R u113 Z2953 113),Z7706,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3848,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1110,(R (R Z5272 u36 36) u100 100),Z1110,Z1110⟩,⟨(R u106 Z2110 106),Z6588,(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3018⟩,⟨⟨Z276,(R (R Z4216 u36 36) u100 100),Z276,Z276⟩,⟨Z1399,(R (R Z5712 u36 36) u100 100),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6935,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3221⟩,⟨⟨(R u15 Z622 15),(R (R Z4570 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1552 u78 78) u90 90),Z6071,(R (R Z1552 u78 78) u90 90),(R (R Z1552 u78 78) u90 90)⟩,⟨(R u113 Z2624 113),Z7423,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3375⟩,⟨⟨Z951,(R Z5057 u78 78),Z951,Z951⟩,⟨(R u102 Z1953 102),(R (R Z6393 u24 24) u88 88),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u63 Z2815 63),(R (R Z7555 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3907,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1168,(R (R Z5342 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2193,Z6632,Z2193,Z2193⟩,(R u124 Z3108 124)⟩,⟨⟨(R u79 Z343 79),Z4310,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1464,(R (R Z5783 u36 36) u100 100),Z1464,Z1464⟩,⟨(R u49 Z2510 49),Z6983,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z726 15),Z4648,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1653 u88 88),Z6272,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u124 Z2684 124),(R (R Z7500 u24 24) u88 88),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3464⟩,⟨⟨(R u18 Z984 18),(R (R Z5107 u78 78) u90 90),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u102 Z1969 102),Z6436,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2882 u24 24),Z7576,(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3686⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4028,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u18 Z1290 18),Z5411,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2312,Z6695,Z2312,Z2312⟩,(R u127 Z3151 127)⟩,⟨⟨Z397,Z4426,Z397,Z397⟩,⟨Z1497,(R (R Z5974 u24 24) u88 88),Z1497,Z1497⟩,⟨(R u113 Z2536 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z753 79),(R Z4757 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6332 u108 108),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3524⟩,⟨⟨Z1025,(R (R (R Z5154 u36 36) u78 78) u100 100),Z1025,Z1025⟩,⟨Z2002,Z6498,Z2002,Z2002⟩,⟨Z2912,Z7672,Z2912,Z2912⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4158 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1361,(R Z5541 u90 90),Z1361,Z1361⟩,⟨Z2364,(R (R Z6800 u24 24) u88 88),Z2364,Z2364⟩,Z3195⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4494,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1514,Z6022,Z1514,Z1514⟩,⟨(R u113 Z2568 113),Z7380,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3318⟩,⟨⟨(R u79 Z794 79),(R Z4821 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1885,(R (R Z6368 u24 24) u88 88),Z1885,Z1885⟩,⟨(R u102 Z2782 102),(R (R Z7536 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3589⟩,⟨⟨Z1071,Z5203,Z1071,Z1071⟩,⟨(R (R Z2053 u36 36) u38 38),Z6545,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2961,Z7728,Z2961,Z2961⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5288,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u106 Z2168 106),Z6602,(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u127 (R u124 Z3045 124) 127)⟩,⟨⟨(R (R Z294 u66 66) u78 78),Z4242,(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨(R u124 Z1427 124),Z5751,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6948 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3225⟩,⟨⟨(R u79 Z659 79),(R (R Z4578 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6076,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),Z7442,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3393⟩,⟨⟨Z964,(R Z5072 u78 78),Z964,Z964⟩,⟨(R u102 Z1957 102),(R (R Z6398 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2840 127),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3978 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1179 u88 88),(R (R Z5363 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2236 u108 108),Z6650,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 (R Z3118 u108 108) 124)⟩,⟨⟨Z353,(R Z4374 u90 90),Z353,Z353⟩,⟨Z1478,Z5827,Z1478,Z1478⟩,⟨(R u49 Z2518 49),Z6995,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z741 15),Z4692,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1659,Z6292,Z1659,Z1659⟩,⟨(R Z2696 u100 100),(R (R Z7504 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3489⟩,⟨⟨(R Z995 u24 24),(R (R Z5114 u78 78) u90 90),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1973 102),Z6450,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2886,Z7587,Z2886,Z2886⟩,Z3696⟩⟩,⟨⟨⟨Z173,Z4038,Z173,Z173⟩,⟨(R u18 Z1299 18),(R (R Z5454 u36 36) u100 100),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2339,Z6721,Z2339,Z2339⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z403 u88 88),Z4446,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1502,Z5982,Z1502,Z1502⟩,⟨(R u113 Z2540 113),Z7321,(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3274 63)⟩,⟨⟨Z758,(R Z4765 u78 78),Z758,Z758⟩,⟨Z1765,Z6348,Z1765,Z1765⟩,⟨(R u113 Z2745 113),(R (R Z7521 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3538⟩,⟨⟨(R Z1046 u17 17),(R Z5184 u78 78),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2016,(R Z6516 u108 108),Z2016,Z2016⟩,⟨(R u49 Z2926 49),Z7691,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4172 u78 78),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1371,(R (R (R Z5547 u36 36) u90 90) u100 100),Z1371,Z1371⟩,⟨(R u102 Z2376 102),(R (R Z6804 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3200⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4510,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨Z1518,Z6040,Z1518,Z1518⟩,⟨(R u113 Z2573 113),(R (R Z7400 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3324⟩,⟨⟨(R u18 Z875 18),Z4855,(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R Z1894 u38 38),(R (R Z6374 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2791 102),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3595⟩,⟨⟨Z1076,(R (R Z5212 u36 36) u100 100),Z1076,Z1076⟩,⟨Z2066,Z6555,Z2066,Z2066⟩,⟨(R (R Z2986 u42 42) u60 60),Z7735,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3875,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5327 u90 90),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u106 (R u74 Z2172 74) 106),Z6608,(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,(R u127 Z3056 127)⟩,⟨⟨(R u15 Z314 15),Z4266,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u76 Z1437 76),(R (R Z5765 u36 36) u100 100),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2478,(R (R (R Z6954 u24 24) u88 88) u108 108),Z2478,Z2478⟩,Z3229⟩,⟨⟨Z680,(R (R Z4588 u36 36) u100 100),Z680,Z680⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6236,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2668 u36 36) u60 60),(R (R Z7489 u24 24) u88 88),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3403⟩,⟨⟨Z969,(R Z5084 u78 78),Z969,Z969⟩,⟨(R u102 Z1961 102),Z6408,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z2849 127),(R (R Z7564 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3996 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,(R (R Z5377 u36 36) u100 100),Z1236,Z1236⟩,⟨Z2241,Z6660,Z2241,Z2241⟩,(R u124 (R Z3122 u108 108) 124)⟩,⟨⟨(R Z377 u24 24),(R (R (R Z4384 u36 36) u90 90) u100 100),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1482,Z5863,Z1482,Z1482⟩,⟨(R u113 Z2527 113),Z7296,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z745 79),Z4706,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6300,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3496⟩,⟨⟨Z1016,(R Z5137 u78 78),Z1016,Z1016⟩,⟨Z1977,Z6472,Z1977,Z1977⟩,⟨Z2897,Z7631,Z2897,Z2897⟩,Z3704⟩⟩,⟨⟨⟨Z194,(R (R Z4134 u78 78) u90 90),Z194,Z194⟩,⟨Z1341,(R (R Z5469 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2343,Z6778,Z2343,Z2343⟩,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z424 1),Z4454,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1506,Z5992,Z1506,Z1506⟩,⟨(R u49 Z2544 49),Z7349,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z766 15),(R (R Z4774 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1808,(R (R Z6356 u24 24) u88 88),Z1808,Z1808⟩,⟨Z2764,(R (R Z7525 u24 24) u88 88),Z2764,Z2764⟩,Z3553⟩,⟨⟨Z1053,(R Z5191 u78 78),Z1053,Z1053⟩,⟨Z2028,Z6526,Z2028,Z2028⟩,⟨(R u113 Z2943 113),Z7697,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3764⟩⟩,⟨⟨⟨Z249,(R Z4186 u78 78),Z249,Z249⟩,⟨Z1388,(R (R Z5613 u36 36) u100 100),Z1388,Z1388⟩,⟨(R u102 Z2382 102),Z6828,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3208⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4522,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1530,(R (R Z6048 u24 24) u88 88),Z1530,Z1530⟩,⟨(R u49 Z2597 49),(R (R Z7404 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3328⟩,⟨⟨(R u18 (R Z887 u17 17) 18),(R (R Z4864 u36 36) u100 100),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R u102 Z1900 102),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2796 102),(R (R Z7546 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3616⟩,⟨⟨Z1084,(R Z5229 u90 90),Z1084,Z1084⟩,⟨Z2076,Z6566,Z2076,Z2076⟩,⟨(R (R Z2991 u42 42) u60 60),Z7766,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3843,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u18 Z1095 18),Z5264,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R Z2104 u42 42),Z6576,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u124 (R u106 Z3003 106) 124)⟩,⟨⟨(R Z271 u38 38),Z4206,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1394,(R (R Z5669 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2401,Z6866,Z2401,Z2401⟩,Z3216⟩,⟨⟨(R u15 Z619 15),(R (R Z4558 u36 36) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1549 u78 78) u90 90),Z6066,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u113 Z2621 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3359⟩,⟨⟨(R Z941 u17 17),Z4897,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1923,(R (R Z6388 u24 24) u88 88),Z1923,Z1923⟩,⟨(R u63 Z2808 63),(R (R Z7551 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1153 u24 24),(R Z5339 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,Z6628,Z2189,Z2189⟩,(R u124 Z3099 124)⟩,⟨⟨(R u79 Z335 79),Z4294,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1452,(R (R Z5779 u36 36) u100 100),Z1452,Z1452⟩,⟨Z2504,Z6959,Z2504,Z2504⟩,(R u63 Z3245 63)⟩,⟨⟨Z695,Z4636,Z695,Z695⟩,⟨(R Z1630 u24 24),Z6256,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u124 Z2678 124),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3458⟩,⟨⟨Z978,(R (R Z5103 u78 78) u90 90),Z978,Z978⟩,⟨(R u102 Z1966 102),Z6422,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2871,Z7569,Z2871,Z2871⟩,Z3680⟩⟩,⟨⟨⟨Z139,(R (R Z4012 u36 36) u100 100),Z139,Z139⟩,⟨(R Z1283 u90 90),Z5405,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2300,(R Z6683 u108 108),Z2300,Z2300⟩,(R u63 Z3136 63)⟩,⟨⟨Z386,(R Z4418 u90 90),Z386,Z386⟩,⟨Z1494,Z5954,Z1494,Z1494⟩,⟨(R u113 Z2532 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z750 79),Z4720,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,Z6320,Z1712,Z1712⟩,⟨(R u113 Z2731 113),(R (R Z7514 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3510⟩,⟨⟨(R Z1021 u88 88),(R (R (R Z5149 u36 36) u78 78) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1990,Z6494,Z1990,Z1990⟩,⟨(R Z2909 u88 88),Z7652,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4146 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1355,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1355,Z1355⟩,⟨Z2351,(R (R Z6796 u24 24) u88 88),Z2351,Z2351⟩,Z3185⟩,⟨⟨(R u15 Z531 15),Z4470,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1511,Z6008,Z1511,Z1511⟩,⟨(R u49 Z2549 49),Z7360,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4789 u36 36) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1815 u100 100),(R (R Z6363 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2778 u38 38),(R (R Z7530 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3578⟩,⟨⟨Z1064,Z5197,Z1064,Z1064⟩,⟨Z2040,Z6540,Z2040,Z2040⟩,⟨(R u113 Z2955 113),Z7712,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3849,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1111,(R (R Z5273 u36 36) u100 100),Z1111,Z1111⟩,⟨(R u106 Z2112 106),Z6594,(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u63 Z3030 63)⟩,⟨⟨(R u102 Z277 102),Z4234,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1405,(R (R Z5713 u36 36) u100 100),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6939,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3222⟩,⟨⟨(R u15 Z630 15),(R (R Z4572 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6072,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),Z7425,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3378⟩,⟨⟨Z952,(R Z5062 u78 78),Z952,Z952⟩,⟨(R u102 Z1954 102),(R (R Z6394 u24 24) u88 88),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z2826 63),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3927,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1171,Z5352,Z1171,Z1171⟩,⟨Z2197,(R Z6636 u108 108),Z2197,Z2197⟩,(R u124 Z3110 124)⟩,⟨⟨(R u79 Z344 79),(R (R Z4330 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1465,(R (R Z5785 u36 36) u100 100),Z1465,Z1465⟩,⟨(R u49 Z2511 49),Z6986,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z728 15),Z4676,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1655,(R Z6276 u108 108),Z1655,Z1655⟩,⟨Z2686,(R (R Z7501 u24 24) u88 88),Z2686,Z2686⟩,Z3465⟩,⟨⟨(R u18 Z985 18),(R (R Z5110 u78 78) u90 90),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u102 Z1970 102),Z6438,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2883 u24 24),Z7577,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3688⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4030,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1292,Z5414,Z1292,Z1292⟩,⟨Z2318,Z6706,Z2318,Z2318⟩,(R u127 Z3152 127)⟩,⟨⟨(R Z400 u88 88),(R (R Z4430 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1499,(R (R Z5976 u24 24) u88 88),Z1499,Z1499⟩,⟨(R u113 Z2537 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4758 u36 36) u78 78) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6335,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2739 113),(R (R Z7518 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3525⟩,⟨⟨Z1026,(R (R (R Z5156 u36 36) u78 78) u100 100),Z1026,Z1026⟩,⟨Z2004,Z6500,Z2004,Z2004⟩,⟨(R u49 Z2914 49),Z7687,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4160 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1364,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1364,Z1364⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R (R Z6801 u24 24) u88 88) u108 108),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3196⟩,⟨⟨(R u79 Z555 79),Z4498,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1515,Z6024,Z1515,Z1515⟩,⟨(R u113 Z2569 113),Z7393,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3319⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4825 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,(R (R Z6370 u24 24) u88 88),Z1886,Z1886⟩,⟨(R u102 Z2787 102),(R (R Z7537 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3591⟩,⟨⟨Z1072,Z5204,Z1072,Z1072⟩,⟨(R u102 Z2058 102),Z6547,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2965,Z7729,Z2965,Z2965⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5289,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6603,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,(R u127 (R u124 Z3049 124) 127)⟩,⟨⟨Z300,Z4250,Z300,Z300⟩,⟨(R u76 Z1428 76),(R (R Z5762 u36 36) u100 100),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6949 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3226⟩,⟨⟨(R u79 Z660 79),(R (R Z4580 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6084 u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),Z7460,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3395⟩,⟨⟨Z965,(R (R Z5074 u78 78) u90 90),Z965,Z965⟩,⟨(R u102 Z1958 102),(R (R Z6399 u24 24) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2841 127),(R (R Z7561 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3982,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1180 u88 88),Z5372,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2237 u108 108),Z6652,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 Z3119 124)⟩,⟨⟨Z354,(R Z4378 u90 90),Z354,Z354⟩,⟨Z1479,Z5834,Z1479,Z1479⟩,⟨(R u49 (R Z2524 u17 17) 49),Z7008,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z742 79),Z4694,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6294 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,(R (R Z7505 u24 24) u88 88),Z2700,Z2700⟩,Z3491⟩,⟨⟨Z1004,(R (R (R Z5117 u36 36) u78 78) u100 100),Z1004,Z1004⟩,⟨(R u102 Z1974 102),Z6454,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2888,Z7604,Z2888,Z2888⟩,Z3697⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4046,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u18 Z1303 18),(R (R Z5465 u36 36) u100 100),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2340,(R (R Z6765 u24 24) u88 88),Z2340,Z2340⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z404 u88 88),Z4448,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1503,Z5984,Z1503,Z1503⟩,⟨Z2541,Z7332,Z2541,Z2541⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u15 Z760 15),(R Z4767 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1783,(R (R Z6350 u24 24) u88 88),Z1783,Z1783⟩,⟨Z2750,(R (R Z7522 u24 24) u88 88),Z2750,Z2750⟩,Z3540⟩,⟨⟨(R Z1048 u17 17),(R Z5186 u78 78),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2024,Z6519,Z2024,Z2024⟩,⟨(R u49 Z2927 49),Z7693,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4174 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1375,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1375,Z1375⟩,⟨Z2377,(R (R Z6805 u24 24) u88 88),Z2377,Z2377⟩,Z3201⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4512,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1519,Z6042,Z1519,Z1519⟩,⟨Z2594,(R (R Z7401 u24 24) u88 88),Z2594,Z2594⟩,Z3325⟩,⟨⟨(R u18 Z878 18),Z4858,(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R Z1896 u38 38),(R (R Z6375 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2793 102),(R (R Z7542 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3613⟩,⟨⟨(R u18 Z1081 18),(R Z5224 u90 90),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u102 Z2070 102),Z6556,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R Z2988 u42 42) u60 60),Z7740,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,(R Z5328 u90 90),Z1129,Z1129⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z6611 u108 108),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u15 Z320 15),Z4270,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u124 Z1438 124),(R (R Z5767 u36 36) u100 100),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2479,(R (R Z6955 u24 24) u88 88),Z2479,Z2479⟩,(R u63 Z3232 63)⟩,⟨⟨Z691,Z4628,Z691,Z691⟩,⟨Z1606,(R (R Z6238 u24 24) u88 88),Z1606,Z1606⟩,⟨(R Z2670 u36 36),(R (R Z7490 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3451⟩,⟨⟨Z970,(R Z5087 u78 78),Z970,Z970⟩,⟨(R u102 Z1962 102),Z6410,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u127 Z2850 127),(R (R Z7565 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,(R (R Z5378 u36 36) u100 100),Z1254,Z1254⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),Z6668,(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,(R u124 (R Z3123 u108 108) 124)⟩,⟨⟨(R Z378 u24 24),(R Z4392 u90 90),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1483,Z5865,Z1483,Z1483⟩,⟨(R u113 Z2528 113),Z7305,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z746 79),Z4708,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6311,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2712 49),(R (R Z7510 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3498⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5138 u36 36) u78 78) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1978,Z6480,Z1978,Z1978⟩,⟨Z2899,Z7642,Z2899,Z2899⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4136 u78 78) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1343,(R (R Z5470 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2344,(R (R Z6779 u24 24) u88 88),Z2344,Z2344⟩,Z3175⟩,⟨⟨(R u1 Z426 1),Z4456,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1507,Z5994,Z1507,Z1507⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7350,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R u15 Z767 15),Z4776,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1809,(R (R Z6358 u24 24) u88 88),Z1809,Z1809⟩,⟨Z2768,(R (R (R Z7526 u24 24) u88 88) u108 108),Z2768,Z2768⟩,Z3564⟩,⟨⟨Z1057,Z5193,Z1057,Z1057⟩,⟨Z2029,Z6534,Z2029,Z2029⟩,⟨(R u113 Z2946 113),Z7699,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3765⟩⟩,⟨⟨⟨Z258,(R Z4188 u78 78),Z258,Z258⟩,⟨Z1389,(R (R Z5614 u36 36) u100 100),Z1389,Z1389⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6835,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,Z3210⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4534,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1535,Z6054,Z1535,Z1535⟩,⟨(R u49 Z2598 49),(R (R Z7405 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3351⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R Z4865 u36 36) u100 100),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u102 Z1901 102),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2798 102),(R (R (R Z7547 u24 24) u88 88) u108 108),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3617⟩,⟨⟨Z1085,(R Z5232 u90 90),Z1085,Z1085⟩,⟨(R Z2081 u100 100),Z6568,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u124 Z2992 124),Z7768,(R u124 Z2992 124),(R u124 Z2992 124)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3845,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1096,Z5267,Z1096,Z1096⟩,⟨(R Z2107 u42 42),Z6580,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u124 (R u106 Z3005 106) 124)⟩,⟨⟨(R Z272 u38 38),Z4210,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1395,(R (R Z5671 u36 36) u100 100),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6882,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3218⟩,⟨⟨(R u15 Z620 15),(R (R Z4560 u36 36) u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1550 u78 78),Z6068,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u113 Z2622 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3372⟩,⟨⟨Z948,Z4900,Z948,Z948⟩,⟨(R u102 Z1951 102),(R (R Z6390 u24 24) u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 Z2811 63),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3633⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3885,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1154 u24 24),Z5340,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,Z6630,Z2191,Z2191⟩,(R u124 Z3101 124)⟩,⟨⟨(R u79 Z340 79),Z4298,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1455,(R (R Z5780 u36 36) u100 100),Z1455,Z1455⟩,⟨(R Z2505 u108 108),Z6973,(R Z2505 u108 108),(R Z2505 u108 108)⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z696 u10 10),Z4638,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R Z1631 u24 24),Z6264,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2680,(R (R Z7498 u24 24) u88 88),Z2680,Z2680⟩,Z3460⟩,⟨⟨Z979,(R (R Z5104 u78 78) u90 90),Z979,Z979⟩,⟨(R u102 Z1967 102),(R Z6432 u108 108),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2880,Z7571,Z2880,Z2880⟩,Z3682⟩⟩,⟨⟨⟨Z141,Z4018,Z141,Z141⟩,⟨(R (R Z1285 u73 73) u90 90),Z5408,(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨Z2303,(R Z6684 u108 108),Z2303,Z2303⟩,(R u63 Z3137 63)⟩,⟨⟨Z390,(R Z4420 u90 90),Z390,Z390⟩,⟨Z1495,Z5968,Z1495,Z1495⟩,⟨(R u113 Z2533 113),(R (R Z7313 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3264⟩,⟨⟨(R u79 Z751 79),Z4726,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6322,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2732 113),(R (R Z7515 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3517⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z5152 u36 36) u78 78) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1999,Z6496,Z1999,Z1999⟩,⟨(R Z2910 u88 88),Z7659,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z4150 u36 36) u78 78) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1356,(R Z5531 u90 90),Z1356,Z1356⟩,⟨Z2352,(R (R Z6797 u24 24) u88 88),Z2352,Z2352⟩,Z3189⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4482,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1512,(R Z6012 u108 108),Z1512,Z1512⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7361,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z792 79),(R (R Z4803 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1817,(R (R Z6364 u24 24) u88 88),Z1817,Z1817⟩,⟨(R Z2779 u38 38),(R (R Z7532 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3581⟩,⟨⟨Z1069,(R (R Z5198 u36 36) u100 100),Z1069,Z1069⟩,⟨Z2050,Z6542,Z2050,Z2050⟩,⟨(R u113 Z2956 113),Z7721,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1112,(R (R Z5274 u36 36) u100 100),Z1112,Z1112⟩,⟨(R u106 Z2115 106),Z6596,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3031 63)⟩,⟨⟨(R u102 Z283 102),Z4238,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R (R Z1418 u12 12) u60 60),(R (R Z5714 u36 36) u100 100),(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6946 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3223⟩,⟨⟨(R u15 Z634 15),(R (R Z4574 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6074,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z7428,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3380⟩,⟨⟨Z960,(R (R (R Z5063 u36 36) u78 78) u100 100),Z960,Z960⟩,⟨(R u102 Z1955 102),(R (R Z6395 u24 24) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2834 127),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3943,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1176 u88 88),(R (R Z5353 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2198,Z6638,Z2198,Z2198⟩,(R u124 Z3112 124)⟩,⟨⟨(R u79 Z346 79),(R (R Z4332 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1470,(R (R Z5787 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u49 Z2514 49),Z6990,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z732 15),Z4680,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1656 u88 88),Z6284,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u124 Z2688 124),(R (R Z7502 u24 24) u88 88),(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3467⟩,⟨⟨(R u18 Z986 18),(R (R Z5111 u78 78) u90 90),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u102 Z1971 102),Z6444,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2884 u24 24),Z7578,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4034,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u18 Z1293 18),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2319,Z6712,Z2319,Z2319⟩,(R u127 Z3153 127)⟩,⟨⟨Z401,(R (R Z4432 u36 36) u100 100),Z401,Z401⟩,⟨Z1500,Z5978,Z1500,Z1500⟩,⟨(R u113 Z2538 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z755 79),(R Z4763 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6336,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2743 113),(R (R Z7519 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3528⟩,⟨⟨Z1027,(R Z5178 u78 78),Z1027,Z1027⟩,⟨Z2010,Z6504,Z2010,Z2010⟩,⟨(R u49 Z2920 49),Z7688,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4168 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1366,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1366,Z1366⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6802 u24 24) u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3197⟩,⟨⟨(R u79 Z556 79),Z4500,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,Z6026,Z1516,Z1516⟩,⟨(R u113 Z2570 113),Z7396,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3320⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4828 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1892 u38 38),(R (R Z6372 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2789 102),(R (R Z7538 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3593⟩,⟨⟨Z1074,Z5205,Z1074,Z1074⟩,⟨(R u102 Z2059 102),Z6548,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2972,Z7730,Z2972,Z2972⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5307,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u106 Z2170 106),Z6604,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u127 (R u124 Z3050 124) 127)⟩,⟨⟨(R u15 Z308 15),(R Z4258 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u124 Z1429 124),(R (R Z5763 u36 36) u100 100),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2454,(R (R Z6950 u24 24) u88 88),Z2454,Z2454⟩,Z3227⟩,⟨⟨(R (R Z669 u73 73) u78 78),(R (R Z4586 u36 36) u100 100),(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6087,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,Z7478,Z2645,Z2645⟩,Z3397⟩,⟨⟨Z966,(R (R (R Z5078 u36 36) u78 78) u100 100),Z966,Z966⟩,⟨(R u102 Z1959 102),(R (R Z6400 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2846 127),(R (R Z7562 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3986,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1181,(R (R Z5374 u36 36) u100 100),Z1181,Z1181⟩,⟨(R Z2238 u108 108),(R Z6656 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 (R Z3120 u108 108) 124)⟩,⟨⟨Z366,(R (R (R Z4382 u36 36) u90 90) u100 100),Z366,Z366⟩,⟨Z1480,Z5836,Z1480,Z1480⟩,⟨(R u113 Z2525 113),Z7026,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z743 79),Z4696,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6296 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2701 49),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3493⟩,⟨⟨Z1005,(R Z5127 u78 78),Z1005,Z1005⟩,⟨(R u102 Z1975 102),Z6464,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2891,Z7622,Z2891,Z2891⟩,Z3701⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4122 u78 78),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u18 Z1306 18),(R (R Z5467 u36 36) u100 100),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2341,Z6768,Z2341,Z2341⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z405 u88 88),Z4450,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1504,Z5986,Z1504,Z1504⟩,⟨(R u49 Z2542 49),Z7343,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z761 15),Z4768,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),(R (R Z6352 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2753,(R (R Z7523 u24 24) u88 88),Z2753,Z2753⟩,Z3542⟩,⟨⟨Z1051,(R Z5187 u78 78),Z1051,Z1051⟩,⟨Z2025,Z6520,Z2025,Z2025⟩,⟨(R u49 Z2932 49),Z7694,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3762⟩⟩,⟨⟨⟨Z244,(R Z4176 u78 78),Z244,Z244⟩,⟨Z1381,(R (R (R Z5550 u36 36) u90 90) u100 100),Z1381,Z1381⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6806,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3202⟩,⟨⟨(R u76 Z599 76),(R (R Z4514 u36 36) u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1520,(R (R Z6046 u24 24) u88 88),Z1520,Z1520⟩,⟨(R u49 Z2595 49),(R (R Z7402 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3326⟩,⟨⟨(R u18 Z879 18),(R (R Z4860 u36 36) u100 100),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z1897,(R (R Z6376 u24 24) u88 88),Z1897,Z1897⟩,⟨Z2794,(R (R Z7544 u24 24) u88 88),Z2794,Z2794⟩,Z3614⟩,⟨⟨(R u18 Z1082 18),(R (R (R Z5225 u36 36) u90 90) u100 100),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u102 Z2071 102),Z6563,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R Z2989 u42 42) u60 60),Z7742,(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3879,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1141,(R Z5329 u90 90),Z1141,Z1141⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z6612 u108 108),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z4274 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u124 (R u76 Z1439 76) 124),(R (R Z5774 u36 36) u100 100),(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨(R Z2501 u108 108),(R (R Z6956 u24 24) u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z692 u10 10),Z4630,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1627 u24 24),(R (R Z6240 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2671 u36 36) u60 60),(R (R Z7491 u24 24) u88 88),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3452⟩,⟨⟨(R u18 Z972 18),(R (R Z5088 u78 78) u90 90),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u102 Z1963 102),Z6412,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 Z2852 127),(R (R Z7566 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1259 u17 17),(R (R Z5379 u36 36) u100 100),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z6669,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,Z3124⟩,⟨⟨(R Z379 u24 24),(R Z4400 u90 90),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1490,Z5867,Z1490,Z1490⟩,⟨(R u113 Z2529 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z747 79),Z4710,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6312,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2717 49),(R (R Z7511 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3501⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z5143 u78 78),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1980,Z6488,Z1980,Z1980⟩,⟨Z2902,Z7643,Z2902,Z2902⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4138 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1349,(R (R Z5472 u36 36) u100 100),Z1349,Z1349⟩,⟨Z2345,(R (R Z6793 u24 24) u88 88),Z2345,Z2345⟩,Z3177⟩,⟨⟨(R Z429 u10 10),Z4458,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1508,Z5998,Z1508,Z1508⟩,⟨(R u49 Z2546 49),Z7351,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u15 Z768 15),Z4780,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1812 u100 100),(R (R Z6359 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2774 u38 38),(R (R Z7527 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3566⟩,⟨⟨Z1058,(R Z5194 u90 90),Z1058,Z1058⟩,⟨Z2030,Z6536,Z2030,Z2030⟩,⟨(R u113 Z2947 113),Z7702,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3769⟩⟩,⟨⟨⟨Z261,Z4190,Z261,Z261⟩,⟨Z1390,(R (R Z5616 u36 36) u100 100),Z1390,Z1390⟩,⟨(R u106 Z2386 106),Z6836,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3211⟩,⟨⟨(R u76 Z608 76),Z4538,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1541,Z6062,Z1541,Z1541⟩,⟨(R u49 Z2608 49),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3352⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R (R Z4867 u36 36) u100 100),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u102 Z1905 102),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2799 102),(R (R Z7548 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3618⟩,⟨⟨Z1086,(R (R Z5237 u36 36) u100 100),Z1086,Z1086⟩,⟨Z2083,Z6570,Z2083,Z2083⟩,⟨(R u124 (R u106 Z2994 106) 124),Z7775,(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3847,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1100 u24 24),(R (R Z5269 u36 36) u100 100),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2108 u42 42),(R Z6584 u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u106 Z3008 106)⟩,⟨⟨(R Z273 u38 38),(R (R Z4214 u36 36) u100 100),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1396,(R (R Z5709 u36 36) u100 100),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6932 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3219⟩,⟨⟨(R u15 Z621 15),(R (R Z4568 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1551 u78 78) u90 90),Z6070,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u113 Z2623 113),Z7412,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3373⟩,⟨⟨Z949,Z4902,Z949,Z949⟩,⟨(R u102 Z1952 102),(R (R Z6392 u24 24) u88 88),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u63 Z2814 63),(R (R Z7554 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3635⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨Z1167,Z5341,Z1167,Z1167⟩,⟨Z2192,Z6631,Z2192,Z2192⟩,(R u124 Z3106 124)⟩,⟨⟨(R u79 Z341 79),Z4302,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1456,(R (R Z5782 u36 36) u100 100),Z1456,Z1456⟩,⟨(R u49 Z2509 49),Z6976,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z697 u10 10),Z4646,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1645,Z6268,Z1645,Z1645⟩,⟨(R u124 Z2682 124),(R (R Z7499 u24 24) u88 88),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3462⟩,⟨⟨Z980,(R (R (R (R Z5105 u36 36) u78 78) u90 90) u100 100),Z980,Z980⟩,⟨(R u102 Z1968 102),Z6435,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2881 u24 24),Z7572,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3684⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4026,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1286 u73 73) u90 90),Z5409,(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨Z2304,(R Z6688 u108 108),Z2304,Z2304⟩,(R u63 Z3140 63)⟩,⟨⟨Z392,Z4424,Z392,Z392⟩,⟨Z1496,Z5970,Z1496,Z1496⟩,⟨(R u113 Z2534 113),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z752 79),(R (R Z4754 u78 78) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6328,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2733 113),(R (R Z7516 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3521⟩,⟨⟨Z1023,(R (R (R Z5153 u36 36) u78 78) u100 100),Z1023,Z1023⟩,⟨Z2001,Z6497,Z2001,Z2001⟩,⟨(R Z2911 u88 88),Z7661,(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z4152 u36 36) u78 78) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1357,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1357,Z1357⟩,⟨Z2358,(R (R Z6799 u24 24) u88 88),Z2358,Z2358⟩,Z3194⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4492,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1513,Z6016,Z1513,Z1513⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7375,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3317⟩,⟨⟨(R u79 Z793 79),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,(R (R Z6366 u24 24) u88 88),Z1871,Z1871⟩,⟨Z2781,(R (R (R Z7534 u24 24) u88 88) u108 108),Z2781,Z2781⟩,Z3587⟩,⟨⟨Z1070,Z5200,Z1070,Z1070⟩,⟨(R (R Z2052 u36 36) u38 38),Z6544,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2958 113),Z7727,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3861,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1122,(R (R Z5276 u36 36) u100 100),Z1122,Z1122⟩,⟨(R Z2135 u73 73),Z6600,(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u102 Z289 102),Z4240,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u76 Z1426 76),(R (R Z5716 u36 36) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6947 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3224⟩,⟨⟨(R u79 Z658 79),(R (R Z4576 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6075,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),Z7440,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3392⟩,⟨⟨Z961,(R Z5069 u78 78),Z961,Z961⟩,⟨(R u102 Z1956 102),(R (R Z6396 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2837 127),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3963,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1177 u88 88),Z5362,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2229,Z6648,Z2229,Z2229⟩,(R u124 Z3115 124)⟩,⟨⟨Z349,Z4356,Z349,Z349⟩,⟨Z1471,Z5824,Z1471,Z1471⟩,⟨(R u49 Z2515 49),Z6992,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z735 15),Z4684,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1657 u88 88),Z6288,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u124 Z2691 124),(R (R Z7503 u24 24) u88 88),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3488⟩,⟨⟨Z990,(R (R Z5112 u78 78) u90 90),Z990,Z990⟩,⟨(R u102 Z1972 102),Z6446,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2885 u24 24),Z7584,(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3691⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4036,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u18 Z1297 18),(R (R Z5433 u36 36) u100 100),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2330,(R (R Z6717 u24 24) u88 88),Z2330,Z2330⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z402 u88 88),Z4438,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1501,Z5980,Z1501,Z1501⟩,⟨(R u113 Z2539 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z757 79),(R Z4764 u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6344,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2744 113),(R (R Z7520 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3536⟩,⟨⟨Z1038,(R Z5183 u78 78),Z1038,Z1038⟩,⟨Z2015,Z6512,Z2015,Z2015⟩,⟨(R u49 Z2921 49),Z7690,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4170 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1369,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1369,Z1369⟩,⟨(R u106 Z2375 106),(R (R Z6803 u24 24) u88 88),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3199⟩,⟨⟨(R u79 Z557 79),Z4502,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1517,Z6028,Z1517,Z1517⟩,⟨(R u113 Z2572 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3323⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4849 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1893 u38 38),(R (R Z6373 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2790,(R (R Z7539 u24 24) u88 88),Z2790,Z2790⟩,Z3594⟩,⟨⟨Z1075,Z5207,Z1075,Z1075⟩,⟨(R u102 Z2060 102),(R Z6552 u108 108),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2983,Z7733,Z2983,Z2983⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1127 u82 82),(R (R Z5317 u36 36) u100 100),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6607,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,(R u127 (R u124 Z3051 124) 127)⟩,⟨⟨(R u15 Z309 15),Z4262,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u124 (R u76 Z1430 76) 124),(R (R Z5764 u36 36) u100 100),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨Z2465,(R (R Z6952 u24 24) u88 88),Z2465,Z2465⟩,Z3228⟩,⟨⟨Z679,(R (R Z4587 u36 36) u100 100),Z679,Z679⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6095,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,Z7484,Z2647,Z2647⟩,Z3399⟩,⟨⟨Z967,(R Z5083 u78 78),Z967,Z967⟩,⟨(R u102 Z1960 102),Z6406,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2847 127),(R (R Z7563 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3994 u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1235,(R (R Z5376 u36 36) u100 100),Z1235,Z1235⟩,⟨(R Z2240 u108 108),Z6659,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u124 (R Z3121 u108 108) 124)⟩,⟨⟨(R Z376 u24 24),(R (R (R Z4383 u36 36) u90 90) u100 100),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1481,Z5853,Z1481,Z1481⟩,⟨(R u113 Z2526 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z744 79),Z4698,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6298,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z7508 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3495⟩,⟨⟨Z1006,(R (R (R Z5128 u36 36) u78 78) u100 100),Z1006,Z1006⟩,⟨(R u102 Z1976 102),Z6466,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2896,Z7629,Z2896,Z2896⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4126 u78 78),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R Z1311 u10 10),(R (R Z5468 u36 36) u100 100),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2342,Z6772,Z2342,Z2342⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z421 1),Z4452,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1505,Z5990,Z1505,Z1505⟩,⟨(R u49 Z2543 49),Z7345,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z762 15),(R Z4770 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1789 u36 36),(R (R Z6354 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2755,(R (R Z7524 u24 24) u88 88),Z2755,Z2755⟩,Z3543⟩,⟨⟨Z1052,(R Z5189 u78 78),Z1052,Z1052⟩,⟨Z2027,Z6522,Z2027,Z2027⟩,⟨(R u113 Z2940 113),Z7695,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3763⟩⟩,⟨⟨⟨Z247,(R Z4178 u78 78),Z247,Z247⟩,⟨Z1382,(R Z5577 u90 90),Z1382,Z1382⟩,⟨(R u106 Z2380 106),Z6817,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3203⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R (R Z4516 u36 36) u100 100),(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1528,(R (R Z6047 u24 24) u88 88),Z1528,Z1528⟩,⟨(R u49 Z2596 49),(R (R Z7403 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3327⟩,⟨⟨(R u18 (R Z886 u17 17) 18),(R (R Z4863 u36 36) u100 100),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R u102 Z1899 102),(R (R Z6380 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2795 102),(R (R Z7545 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3615⟩,⟨⟨(R u18 Z1083 18),(R Z5227 u90 90),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u102 Z2072 102),Z6564,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2990 u42 42),Z7758,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1142,(R (R (R Z5330 u36 36) u90 90) u100 100),Z1142,Z1142⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6615,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u79 Z331 79),(R (R Z4276 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u124 (R u76 Z1440 76) 124),(R (R Z5775 u36 36) u100 100),(R u124 (R u76 Z1440 76) 124),(R u124 (R u76 Z1440 76) 124)⟩,⟨(R Z2502 u108 108),(R (R Z6957 u24 24) u88 88),(R Z2502 u108 108),(R Z2502 u108 108)⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z693 u10 10),Z4632,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R Z1628 u24 24),Z6244,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2672 u36 36) u60 60),(R (R Z7493 u24 24) u88 88),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,Z3455⟩,⟨⟨(R u18 Z973 18),(R (R (R Z5092 u36 36) u78 78) u100 100),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u102 Z1964 102),Z6416,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2855,Z7567,Z2855,Z2855⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4006,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1274,(R (R Z5381 u36 36) u100 100),Z1274,Z1274⟩,⟨(R (R (R (R Z2266 u12 12) u36 36) u42 42) u60 60),Z6672,(R (R (R (R Z2266 u12 12) u36 36) u42 42) u60 60),(R (R (R (R Z2266 u12 12) u36 36) u42 42) u60 60)⟩,(R u63 Z3127 63)⟩,⟨⟨Z380,(R Z4408 u90 90),Z380,Z380⟩,⟨Z1491,Z5870,Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z748 79),Z4712,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6314,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z7512 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3505⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R Z5144 u78 78),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1981,Z6490,Z1981,Z1981⟩,⟨(R Z2907 u88 88),Z7645,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4140 u78 78),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1350,Z5499,Z1350,Z1350⟩,⟨Z2347,(R (R Z6794 u24 24) u88 88),Z2347,Z2347⟩,Z3183⟩,⟨⟨Z512,Z4466,Z512,Z512⟩,⟨Z1509,Z6002,Z1509,Z1509⟩,⟨(R u49 Z2547 49),Z7352,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4781,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1813 u100 100),(R (R Z6360 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2776 u38 38),(R (R Z7528 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3572⟩,⟨⟨Z1059,Z5195,Z1059,Z1059⟩,⟨Z2038,Z6538,Z2038,Z2038⟩,⟨(R u113 Z2952 113),Z7704,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3773⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4198 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1392,(R (R Z5653 u36 36) u100 100),Z1392,Z1392⟩,⟨(R u102 Z2388 102),Z6837,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3212⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4542,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R (R Z1547 u78 78) u90 90),Z6063,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u49 Z2609 49),(R (R Z7407 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3353⟩,⟨⟨Z917,Z4882,Z917,Z917⟩,⟨(R u102 Z1906 102),(R (R Z6386 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2801,(R (R Z7549 u24 24) u88 88),Z2801,Z2801⟩,Z3619⟩,⟨⟨(R u18 Z1093 18),(R (R Z5248 u36 36) u100 100),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2095,Z6572,Z2095,Z2095⟩,⟨(R u106 Z2997 106),Z7786,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25719 ok25719)
