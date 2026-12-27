import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s18930 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 5637472272) (lf 90117) (lf 90117)) (node (lf 10773096719422698307588) (lf 1004403881369075724) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15637979273) (lf 882808892198191142) (lf 15637979273) (lf 15637979273)) (lf 66528440393833)) (node (node (lf 10403029131) (lf 963853890657894424) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964965) (lf 107764958822456) (lf 59926403964965) (lf 59926403964965)) (lf 9076798002144061571222) (lf 1007735)) (node (node (lf 85771907383428) (lf 1135043453861691432) (lf 85771907383428) (lf 85771907383428)) (node (lf 11289920815357025861650) (lf 8117197971152999383048) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1990885) (lf 3359007)) (node (node (lf 33537319477269) (lf 16912449648) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311901) (lf 7969732111551181389844) (lf 68723839311901) (lf 68723839311901)) (lf 13429734148749317144620) (lf 3309923))) (node (node (node (lf 7158066364012550996100) (lf 638992) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 1004403881905946644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1810629) (lf 9003056040948131495986) (lf 1810629) (lf 1810629)) (lf 141303956283609)) (node (node (lf 95118293049483) (lf 119857237147676) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304812884139) (lf 115461875818578) (lf 130304812884139) (lf 130304812884139)) (lf 14564384921) (lf 1958079)) (node (node (lf 14429905047) (lf 981879282807242796) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669479) (lf 6789149491433807593480) (lf 135802102669479) (lf 135802102669479)) (lf 15638241445) (lf 3326251)) (node (node (lf 103914386137229) (lf 119854284357716) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 972885281584381972) (lf 1564735) (lf 1564735)) (lf 13577380161132323242088) (lf 3195253))) (node (node (node (lf 13221798021) (lf 117655261069328) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999399) (lf 1004418176631062564) (lf 57728185999399) (lf 57728185999399)) (node (lf 63228026200147) (lf 909834889485434940) (lf 63228026200147) (lf 63228026200147)) (lf 16980599019)) (node (node (lf 1140957193) (lf 94564442800168) (lf 1140957193) (lf 1140957193)) (node (lf 131403384971431) (lf 1004423676470984774) (lf 131403384971431) (lf 131403384971431)) (lf 68725718605909) (lf 3187075)) (node (node (lf 88520954912905) (lf 963865985285799982) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524816023593) (lf 972885280779075592) (lf 66524816023593) (lf 66524816023593)) (lf 16577798375) (lf 3162439)) (node (node (lf 1319055) (lf 138546787516512) (lf 1319055) (lf 1319055)) (node (lf 1153027620231151776) (lf 7305658340891777351716) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16309182643) (lf 3473791))) (node (node (node (lf 13356032135) (lf 1116976278524985368) (lf 13356032135) (lf 13356032135)) (node (lf 102816082665643) (lf 1062972118746890278) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933972369429) (lf 990907379896516690) (lf 48933972369429) (lf 48933972369429)) (lf 114852675792889672658288700)) (node (node (lf 14161436819) (lf 864793387331960872) (lf 14161436819) (lf 14161436819)) (node (lf 3020234769) (lf 1099000918718709842) (lf 3020234769) (lf 3020234769)) (lf 1827035) (lf 3244301)) (node (node (lf 1946378251) (lf 12885819456) (lf 1946378251) (lf 1946378251)) (node (lf 67623924949035) (lf 882796795825274892) (lf 67623924949035) (lf 67623924949035)) (lf 136355080093924) (lf 3408215)) (node (node (lf 2214797329) (lf 1004411577682149384) (lf 2214797329) (lf 2214797329)) (node (lf 14430036103) (lf 1044942876696182820) (lf 14430036103) (lf 14430036103)) (lf 138554908754148) (lf 117655261069347)))) (node (node (node (node (lf 90119) (lf 138546786926608) (lf 90119) (lf 90119)) (node (lf 10773348923200854310916) (lf 1004411577950584844) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15638143113) (lf 1044942876830400550) (lf 15638143113) (lf 15638143113)) (lf 66528305946681)) (node (node (lf 11476885643) (lf 864776894657396764) (lf 11476885643) (lf 11476885643)) (node (lf 4094009381) (lf 972882535221231672) (lf 4094009381) (lf 4094009381)) (lf 53332287348821) (lf 2105591)) (node (node (lf 3691192343) (lf 100067101294636) (lf 3691192343) (lf 3691192343)) (node (lf 1089973376620322978) (lf 6936642379230459625480) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1990851) (lf 3178789)) (node (node (lf 51131384569877) (lf 963875880890449984) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187741) (lf 8560036929110215540756) (lf 106115557187741) (lf 106115557187741)) (lf 15906726061) (lf 3228009))) (node (node (node (lf 2483101701) (lf 786448) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 1004413777510744084) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1810573) (lf 8560136028093227171896) (lf 1810573) (lf 1810573)) (lf 136905641107641)) (node (node (lf 10537246853) (lf 7084369465202851627036) (lf 10537246853) (lf 10537246853)) (node (lf 130303739076749) (lf 120959433957468) (lf 130303739076749) (lf 130303739076749)) (lf 51133398278219) (lf 8658067569)) (node (node (lf 48932092846101) (lf 981879284283686956) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651925158) (lf 9002812823478508863496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16443547813) (lf 3195187)) (node (node (lf 6936696433977169445004) (lf 136347495694420) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581247) (lf 1098986071150985236) (lf 1581247) (lf 1581247)) (lf 7986896947) (lf 3252619))) (node (node (node (lf 4764803079) (lf 1135026961187029008) (lf 4764803079) (lf 4764803079)) (node (lf 7046766629) (lf 1099000915631702052) (lf 7046766629) (lf 7046766629)) (node (lf 102158438002440724053245970) (lf 8560235109484052758588) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846315707)) (node (node (lf 5570207763) (lf 819750793317302312) (lf 5570207763) (lf 5570207763)) (node (lf 1071961176664260774) (lf 1004418179181199434) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 53332555767837) (lf 3285391)) (node (node (lf 119307280490633) (lf 1135002771931398190) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719513) (lf 1098986070345678856) (lf 106115288719513) (lf 106115288719513)) (lf 16040911015) (lf 3244363)) (node (node (lf 1269903) (lf 122610042732607) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 8560036937906308562980) (lf 680003) (lf 680003)) (lf 68727597867093) (lf 1597456))) (node (node (node (lf 79790579942186610048679940) (lf 105563317338136) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102816082649227) (lf 891817740988891178) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672078421) (lf 990910678431400024) (lf 64327672078421) (lf 64327672078421)) (lf 141304224719069)) (node (node (lf 10182728842672787832836) (lf 117653516222504) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7583670289) (lf 1099000919121363032) (lf 7583670289) (lf 7583670289)) (lf 106390194929471084095537184) (lf 3457297)) (node (node (lf 10537361555) (lf 14630469716) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648923) (lf 882806691430072332) (lf 103916399648923) (lf 103916399648923)) (lf 7449960523) (lf 3293529)) (node (node (lf 10805813401) (lf 1044940126038065160) (lf 10805813401) (lf 10805813401)) (node (lf 13356277897) (lf 8707836070477622345764) (lf 13356277897) (lf 13356277897)) (lf 7986798647) (lf 774702701744422928)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864785690750451728) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 1004423672578670604) (lf 125355399856260) (lf 125355399856260)) (node (lf 1053962173196812426) (lf 9002983976757023670310) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 113643491687329514818043960)) (node (node (lf 1155085) (lf 94568469331996) (lf 1155085) (lf 1155085)) (node (lf 7315234829) (lf 122608701374524) (lf 7315234829) (lf 7315234829)) (lf 53332287348761) (lf 2056439)) (node (node (lf 10268893331) (lf 11543511084) (lf 10268893331) (lf 10268893331)) (node (lf 1499191) (lf 8559955857719852957704) (lf 1499191) (lf 1499191)) (lf 7315726437) (lf 3309861)) (node (node (lf 85837127663781805736280076) (lf 119852807913550) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115557073053) (lf 8560117993903508357140) (lf 106115557073053) (lf 106115557073053)) (lf 7584211023) (lf 3178861))) (node (node (node (lf 9463472261) (lf 105560632983568) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1044957719029415956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906414733) (lf 972885284000301112) (lf 15906414733) (lf 15906414733)) (lf 9445854497302812360888)) (node (node (lf 1140973575) (lf 85768350105628) (lf 1140973575) (lf 1140973575)) (node (lf 1062944631225090188) (lf 129755526979692) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 9224371956933029675210) (lf 8657969249)) (node (node (lf 84628054252196339615170568) (lf 102266258800686) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1515577) (lf 882808890184925192) (lf 1515577) (lf 1515577)) (lf 7986815079) (lf 3359035)) (node (node (lf 8117414155484147122316) (lf 981902372954128470) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 8707836061681529323540) (lf 1581121) (lf 1581121)) (lf 16577896691) (lf 3187075))) (node (node (node (lf 9597689991) (lf 85772107743256) (lf 9597689991) (lf 9597689991)) (node (lf 3825541129) (lf 122608701194278) (lf 3825541129) (lf 3825541129)) (node (lf 133605092909203) (lf 8707908141265799938108) (lf 133605092909203) (lf 133605092909203)) (lf 2072701)) (node (node (lf 10134659219) (lf 12482723880) (lf 10134659219) (lf 10134659219)) (node (lf 3154485265) (lf 1044957722653294666) (lf 3154485265) (lf 3154485265)) (lf 14832853149) (lf 3178761)) (node (node (lf 119309428072601) (lf 138550679928886) (lf 119309428072601) (lf 119309428072601)) (node (lf 105565532897432) (lf 6789068428839538032652) (lf 105565532897432) (lf 105565532897432)) (lf 1908841) (lf 3359055)) (node (node (lf 1564823) (lf 1004384089891045384) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 9002812838871671652388) (lf 1728707) (lf 1728707)) (lf 13724918087124272316500) (lf 917539))) (node (node (node (lf 10268778629) (lf 10201333784) (lf 10268778629) (lf 10268778629)) (node (lf 8633913990596238000266) (lf 107764958773298) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48934106587207) (lf 1044956072983199836) (lf 48934106587207) (lf 48934106587207)) (lf 139104664395965)) (node (node (lf 10182981046450943836164) (lf 138546787287080) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7583834129) (lf 1099000919389798492) (lf 7583834129) (lf 7583834129)) (lf 876645) (lf 3293461)) (node (node (lf 12550627475) (lf 14362083414) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 972885281047511052) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16040943819) (lf 3375457)) (node (node (lf 303139) (lf 1099000913752653832) (lf 303139) (lf 303139)) (node (lf 15638143175) (lf 8707908128071660404772) (lf 15638143175) (lf 15638143175)) (lf 16712130775) (lf 864776894657298448)))) (node (node (node (node (lf 1335429) (lf 1135002771930857488) (lf 1335429) (lf 1335429)) (node (lf 30239724199943) (lf 1062972117002059788) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663117) (lf 945863685833375794) (lf 1663117) (lf 1663117)) (lf 136905775554777)) (node (node (lf 9887652990688889487364) (lf 102265050841116) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460059301) (lf 108864806051910) (lf 103915460059301) (lf 103915460059301)) (lf 66526426865689) (lf 2023663)) (node (node (lf 12282159251) (lf 819749697698054188) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 882795696045195272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7315693605) (lf 3309863)) (node (node (lf 103914386186381) (lf 117655261069396) (lf 103914386186381) (lf 103914386186381)) (node (lf 864795044787617948) (lf 8560136008302017871892) (lf 864795044787617948) (lf 864795044787617948)) (lf 131407344877742) (lf 3285391))) (node (node (node (lf 10000375941) (lf 7516880912) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 107764958658596) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322920488879339945998) (lf 1098986073566904376) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 9445854496202495295672)) (node (node (lf 11745222791) (lf 9298140883638609985564) (lf 11745222791) (lf 11745222791)) (node (lf 3154468903) (lf 909835989198389318) (lf 3154468903) (lf 3154468903)) (lf 1810525) (lf 17249050817)) (node (node (lf 101715094462613) (lf 138550143057966) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772715033) (lf 8117414143935113560072) (lf 31339772715033) (lf 31339772715033)) (lf 7986798663) (lf 3277117)) (node (node (lf 188431) (lf 119854284406874) (lf 188431) (lf 188431)) (node (lf 141300197728441) (lf 6567788577942053109796) (lf 141300197728441) (lf 141300197728441)) (lf 16577880275) (lf 3539325))) (node (node (node (lf 11208351879) (lf 83568521183256) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 1004421475300212774) (lf 1400875) (lf 1400875)) (node (lf 1089990970752647314) (lf 945866985576218698) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 68727329366077)) (node (node (lf 12013723795) (lf 786472) (lf 12013723795) (lf 12013723795)) (node (lf 7583686697) (lf 1004421478253002834) (lf 7583686697) (lf 7583686697)) (lf 794719) (lf 3293449)) (node (node (lf 7969822190145161576596) (lf 138550948364346) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136352328261784) (lf 9002677717688710758412) (lf 136352328261784) (lf 136352328261784)) (lf 13282160193960349040680) (lf 3227987)) (node (node (lf 2214830105) (lf 1004400582565707784) (lf 2214830105) (lf 2214830105)) (node (lf 47834057990151) (lf 9002839860469435924516) (lf 47834057990151) (lf 47834057990151)) (lf 139104933028069) (lf 119852807913507))) (node (node (node (lf 2885804043) (lf 981868287690965016) (lf 2885804043) (lf 2885804043)) (node (lf 4094009387) (lf 1004423675128807474) (lf 4094009387) (lf 4094009387)) (node (lf 47834326425623) (lf 1099005865581510760) (lf 47834326425623) (lf 47834326425623)) (lf 9445872513899808129212)) (node (node (lf 702645114753925252) (lf 136347495694376) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 32439284424723) (lf 1099008066416705644) (lf 32439284424723) (lf 32439284424723)) (lf 942187) (lf 3375389)) (node (node (lf 14698373275) (lf 138553095848026) (lf 14698373275) (lf 14698373275)) (node (lf 1548349) (lf 8560280119092047478796) (lf 1548349) (lf 1548349)) (lf 15772246187) (lf 3490145)) (node (node (lf 1351843) (lf 1004393985764278284) (lf 1351843) (lf 1351843)) (node (lf 1908933) (lf 7969822193439333613606) (lf 1908933) (lf 1908933)) (lf 16577781975) (lf 95660598951952))))) (node (node (node (node (node (lf 155653) (lf 6442778640) (lf 155653) (lf 155653)) (node (lf 10773348923201055662114) (lf 1004406080392364044) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1908953) (lf 891820489499525158) (lf 1908953) (lf 1908953)) (lf 70926621122665)) (node (node (lf 11476770955) (lf 9150548914451132366872) (lf 11476770955) (lf 11476770955)) (node (lf 33538124898317) (lf 122608701341752) (lf 33538124898317) (lf 33538124898317)) (lf 9076798002144061472918) (lf 974959)) (node (node (lf 85772108734596) (lf 95669054717996) (lf 85772108734596) (lf 85772108734596)) (node (lf 102816619585683) (lf 6051198663690790535176) (lf 102816619585683) (lf 102816619585683)) (lf 1925351) (lf 3408159)) (node (node (lf 51129505521677) (lf 864791191529979958) (lf 51129505521677) (lf 51129505521677)) (node (lf 11658900736126696767532) (lf 8560027921910960783380) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 13429788193594314407980) (lf 3342691))) (node (node (node (lf 1089541) (lf 688144) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 1004406080929234964) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1941701) (lf 9003074055346641010738) (lf 1941701) (lf 1941701)) (lf 141303956283577)) (node (node (lf 10537246859) (lf 10469769244) (lf 10537246859) (lf 10537246859)) (node (lf 130303739125901) (lf 122609640964178) (lf 130303739125901) (lf 130303739125901)) (lf 16711884953) (lf 9445859000902036996286)) (node (node (lf 1253401) (lf 94565516869676) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 882796795556839432) (lf 100617327796375) (lf 100617327796375)) (lf 16443613413) (lf 3211569)) (node (node (lf 121506572181645) (lf 1117012562409111636) (lf 121506572181645) (lf 121506572181645)) (node (lf 532543) (lf 990899680093896724) (lf 532543) (lf 532543)) (lf 1990771) (lf 3277173))) (node (node (node (lf 7231862348606289805445) (lf 1117010363385823248) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 1004423674189283364) (lf 57727112241161) (lf 57727112241161)) (node (lf 63228026216531) (lf 1044942878306795580) (lf 63228026216531) (lf 63228026216531)) (lf 16980599003)) (node (node (lf 10035172900632860393480) (lf 94565516541992) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 131403384971407) (lf 1044957722384859206) (lf 131403384971407) (lf 131403384971407)) (lf 51133398294557) (lf 3219847)) (node (node (lf 101715631349909) (lf 981880383795314734) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524816023577) (lf 990899679288590344) (lf 66524816023577) (lf 66524816023577)) (lf 15638257863) (lf 3227975)) (node (node (lf 1564833) (lf 14966882367) (lf 1564833) (lf 1564833)) (node (lf 1153027620231119008) (lf 7748380198661611896868) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 9224480056519836713138) (lf 3506559))) (node (node (node (lf 1122313) (lf 774702706307989528) (lf 1122313) (lf 1122313)) (node (lf 96218878664843) (lf 1099000915765919782) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327672045651) (lf 1044950575425060946) (lf 64327672045651) (lf 64327672045651)) (lf 114852675792889672121417788)) (node (node (lf 7748434236364146507923) (lf 102261024309288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583670313) (lf 1004423677678944344) (lf 7583670313) (lf 7583670313)) (lf 1827031) (lf 3260685)) (node (node (lf 3959660571) (lf 136352327729216) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 8707628891700623392780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1925227) (lf 3424599)) (node (node (lf 6509830169) (lf 1004418174752014344) (lf 6509830169) (lf 6509830169)) (node (lf 1035945575395639430) (lf 1062957275205697572) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 138555110105316) (lf 1135024762163740707)))) (node (node (node (node (lf 155655) (lf 783720896249823248) (lf 155655) (lf 155655)) (node (lf 125905692565637) (lf 1004413776973873164) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874094915720) (lf 1062957275339915302) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 70926621024313)) (node (node (lf 13624369291) (lf 85767544438812) (lf 13624369291) (lf 13624369291)) (node (lf 3020201997) (lf 1004421476508172344) (lf 3020201997) (lf 3020201997)) (lf 66526426882133) (lf 2105583)) (node (node (lf 5838675991) (lf 105564659515436) (lf 5838675991) (lf 5838675991)) (node (lf 1089971177395601554) (lf 882786899952041992) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1990819) (lf 3195173)) (node (node (lf 51131384569869) (lf 981890279399964736) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399599773) (lf 882803393432010772) (lf 103916399599773) (lf 103916399599773)) (lf 15906676909) (lf 3260777))) (node (node (node (lf 1409392645) (lf 917520) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652258) (lf 1004418175557320724) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1941645) (lf 9002857885863061717048) (lf 1941645) (lf 1941645)) (lf 141303956185273)) (node (node (lf 11610988677) (lf 864776897878818844) (lf 11610988677) (lf 11610988677)) (node (lf 130304812884109) (lf 122610312052828) (lf 130304812884109) (lf 130304812884109)) (lf 104576584825608357357961242) (lf 8658067553)) (node (node (lf 48932092846089) (lf 94565516967980) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653869361651925142) (lf 882806691161636872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15369543845) (lf 3309875)) (node (node (lf 8117288054694580748428) (lf 138546787385428) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564859) (lf 9002920916466635718676) (lf 1564859) (lf 1564859)) (lf 8255332435) (lf 3424633))) (node (node (node (lf 4764852231) (lf 136347495694352) (lf 4764852231) (lf 4764852231)) (node (lf 31338833158153) (lf 1004400584578973734) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438020455122562727954) (lf 8560262131081817030716) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846250203)) (node (node (lf 3422773267) (lf 837765192095219752) (lf 3422773267) (lf 3422773267)) (node (lf 1071961176664260750) (lf 1004421477716131914) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 68725987057693) (lf 3293443)) (node (node (lf 119309428007061) (lf 105565330604086) (lf 119309428007061) (lf 119309428007061)) (node (lf 136902151184567) (lf 8560280116893024223240) (lf 136902151184567) (lf 136902151184567)) (lf 16577781959) (lf 3260747)) (node (node (lf 1564827) (lf 122610311200831) (lf 1564827) (lf 1564827)) (node (lf 1614019) (lf 8707610890496253411364) (lf 1614019) (lf 1614019)) (lf 66528306045013) (lf 1335336))) (node (node (node (lf 9740061023700435124228) (lf 10201235480) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6862972516324592599178) (lf 1004423674591936554) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51133264076821) (lf 1044953873959944280) (lf 51133264076821) (lf 51133264076821)) (lf 141304224719037)) (node (node (lf 83418980732527781374738436) (lf 6443139112) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362412049) (lf 1044956072647655516) (lf 4362412049) (lf 4362412049)) (lf 12987084341976450695200) (lf 3178773)) (node (node (lf 10537361547) (lf 786516) (lf 10537361547) (lf 10537361547)) (node (lf 103916399583387) (lf 7969822179145682452492) (lf 103916399583387) (lf 103916399583387)) (lf 8255266891) (lf 3359067)) (node (node (lf 12953329821) (lf 1044957718224109576) (lf 12953329821) (lf 12953329821)) (node (lf 1777863) (lf 9002983975657512042532) (lf 1777863) (lf 1777863)) (lf 7986667575) (lf 10200743952)))) (node (node (node (node (lf 1106053) (lf 94564442800144) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 1044940126306500620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663173) (lf 8707908129171172032550) (lf 1663173) (lf 1663173)) (lf 113643749955258445145505848)) (node (node (lf 24740957921293) (lf 8043555121041219354652) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538124849165) (lf 1004423675799896124) (lf 33538124849165) (lf 33538124849165)) (lf 66526426882073) (lf 2056431)) (node (node (lf 10268893319) (lf 11543642156) (lf 10268893319) (lf 10268893319)) (node (lf 31339772796967) (lf 9002677715489687502856) (lf 31339772796967) (lf 31339772796967)) (lf 7852597349) (lf 3326245)) (node (node (lf 86322065875085) (lf 119853210615886) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472877) (lf 8707691946493453205524) (lf 139101174472877) (lf 139101174472877)) (lf 7449927727) (lf 3244397))) (node (node (node (lf 10000343173) (lf 117653516222480) (lf 10000343173) (lf 10000343173)) (node (lf 2751782949) (lf 1062972117538930708) (lf 2751782949) (lf 2751782949)) (node (lf 1062970471896088716) (lf 990899682509815864) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 9445854497302812229816)) (node (node (lf 5301739535) (lf 1116978477548601372) (lf 5301739535) (lf 5301739535)) (node (lf 1062952877763674252) (lf 129757338959980) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 9224371956933029675162) (lf 8657969217)) (node (node (lf 84628054252200188107210760) (lf 105564793733166) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35737953558569) (lf 7453331357280361742344) (lf 35737953558569) (lf 35737953558569)) (lf 7047274567) (lf 3391803)) (node (node (lf 8117414157133615890572) (lf 9150566962934502342742) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4362575929) (lf 8560280123490093989908) (lf 4362575929) (lf 4362575929)) (lf 16846332147) (lf 3219847))) (node (node (node (lf 10134560903) (lf 702645110390882328) (lf 10134560903) (lf 10134560903)) (node (lf 7046897705) (lf 1004411579695415334) (lf 7046897705) (lf 7046897705)) (node (lf 1089990970954113218) (lf 9003056046445689634876) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 68727732084829)) (node (node (lf 10403094675) (lf 12885426216) (lf 10403094675) (lf 10403094675)) (node (lf 7583686701) (lf 1062960575552520266) (lf 7583686701) (lf 7583686701)) (lf 16980353181) (lf 3211529)) (node (node (lf 119309428007049) (lf 105565599039546) (lf 119309428007049) (lf 119309428007049)) (node (lf 136352328261814) (lf 6936642381429482881036) (lf 136352328261814) (lf 136352328261814)) (lf 66528037642281) (lf 3457359)) (node (node (lf 1826967) (lf 860277697908342792) (lf 1826967) (lf 1826967)) (node (lf 1876165) (lf 882806693040685092) (lf 1876165) (lf 1876165)) (lf 13724936101522781798484) (lf 1335408))) (node (node (node (lf 83572078723204) (lf 10201464856) (lf 83572078723204) (lf 83572078723204)) (node (lf 8633913991695749628042) (lf 122608701292594) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 65426915254355) (lf 1062970471492714588) (lf 65426915254355) (lf 65426915254355)) (lf 139104127525053)) (node (node (lf 10182981046451145187332) (lf 117654187327528) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11215908652483279650832) (lf 1062977068226936936) (lf 11215908652483279650832) (lf 11215908652483279650832)) (lf 942181) (lf 3326229)) (node (node (lf 14698111123) (lf 14362214486) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 1044942875085570060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16040943787) (lf 3408225)) (node (node (lf 319523) (lf 1004384090159480844) (lf 319523) (lf 319523)) (node (lf 14564253833) (lf 882798996593393702) (lf 14564253833) (lf 14564253833)) (lf 16712130743) (lf 85769423388688)))) (node (node (node (node (lf 1138823) (lf 12214255632) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 1099000914021089292) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832722117) (lf 1062957276145221682) (lf 14832722117) (lf 14832722117)) (lf 136905775554745)) (node (node (lf 9887652997286160605194) (lf 105563585773596) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 95119232770189) (lf 122608835657798) (lf 95119232770189) (lf 95119232770189)) (lf 66526963769369) (lf 2023647)) (node (node (lf 14429642899) (lf 837764096207568940) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 7969732104954111623176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7852564517) (lf 3162411)) (node (node (lf 103914654638229) (lf 1117010363385823316) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135012671898730668) (lf 8707709960891962720276) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 7584211053) (lf 3457393))) (node (node (node (lf 11074117765) (lf 136347495596048) (lf 11074117765) (lf 11074117765)) (node (lf 3825541159) (lf 122608701177892) (lf 3825541159) (lf 3825541159)) (node (lf 12322920488879339913230) (lf 7969885253729721565240) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8389615675)) (node (node (lf 95667109314694) (lf 1134992876326617116) (lf 95667109314694) (lf 95667109314694)) (node (lf 25841409253391) (lf 1004413780866187334) (lf 25841409253391) (lf 25841409253391)) (lf 53332555817045) (lf 17249018049)) (node (node (lf 119307280507029) (lf 6863008546213539004462) (lf 119307280507029) (lf 119307280507029)) (node (lf 66524279136297) (lf 8560136001704948105224) (lf 66524279136297) (lf 66524279136297)) (lf 7986798631) (lf 3350935)) (node (node (lf 86441664369572614215221262) (lf 1117012562409160794) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 869299194305118368) (lf 6789149506826970382372) (lf 869299194305118368) (lf 869299194305118368)) (lf 16577880243) (lf 3359103))) (node (node (node (lf 13355835527) (lf 963853888912687128) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532267570048622626) (lf 1004423674323501094) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8929206034056095482002) (lf 1062960575888064586) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 68727329235005)) (node (node (lf 14161207443) (lf 917544) (lf 14161207443) (lf 14161207443)) (node (lf 4362461201) (lf 1004423677276291154) (lf 4362461201) (lf 4362461201)) (lf 778331) (lf 3326217)) (node (node (lf 7969822186296669536392) (lf 12885590080) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1531963) (lf 6125057699778824273932) (lf 1531963) (lf 1531963)) (lf 13282196222757368004648) (lf 3277139)) (node (node (lf 2214830097) (lf 1004403881100640264) (lf 2214830097) (lf 2214830097)) (node (lf 12027736546106338197510) (lf 7969840206738331500580) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1135043461982863588) (lf 7516880931))) (node (node (node (lf 2885902347) (lf 83569326850072) (lf 2885902347) (lf 2885902347)) (node (lf 3020251149) (lf 1044957721042681906) (lf 3020251149) (lf 3020251149)) (node (lf 103367511432038939215151126) (lf 1099008064604766316) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9335178535360133824700)) (node (node (lf 702645114753925252) (lf 138546787385384) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 63225878470707) (lf 5460866824533992112136) (lf 63225878470707) (lf 63225878470707)) (lf 106994141370981130044981282) (lf 3391773)) (node (node (lf 8043618171440365453450) (lf 917600) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026781) (lf 9003001976861882023948) (lf 35738222026781) (lf 35738222026781)) (lf 1941613) (lf 3514795)) (node (node (lf 1368227) (lf 860280996711710732) (lf 1368227) (lf 1368227)) (node (lf 1613961) (lf 8560118003799113007142) (lf 1613961) (lf 1613961)) (lf 16577781943) (lf 327696))))) (node (node (node (node (node (lf 286725) (lf 7516520464) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 107764958461964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1777801) (lf 945863685028069414) (lf 1777801) (lf 1777801)) (lf 66528306077785)) (node (node (lf 11476787339) (lf 1116976278525444120) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723179) (lf 1004411580903374904) (lf 59927477723179) (lf 59927477723179)) (lf 9076798001593970114710) (lf 115457138689183988937637950)) (node (node (lf 1677910035) (lf 7084333445201925619756) (lf 1677910035) (lf 1677910035)) (node (lf 133603213631667) (lf 6124985639985762959368) (lf 133603213631667) (lf 133603213631667)) (lf 1990887) (lf 3490079)) (node (node (lf 33537050976269) (lf 102261024473146) (lf 33537050976269) (lf 33537050976269)) (node (lf 11658900734477227884572) (lf 8707601874500905631764) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 13429788191944845590572) (lf 3178857))) (node (node (node (lf 872488965) (lf 14362001424) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 107764958527508) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613965) (lf 882808893406150712) (lf 1613965) (lf 1613965)) (lf 136905641238745)) (node (node (lf 11610988683) (lf 10469900316) (lf 11610988683) (lf 11610988683)) (node (lf 103915460010125) (lf 118760410701912) (lf 103915460010125) (lf 103915460010125)) (lf 136354006220952) (lf 2105473)) (node (node (lf 31337759285257) (lf 963864885774172204) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968418983) (lf 7969741112153366380552) (lf 135801968418983) (lf 135801968418983)) (lf 15906676901) (lf 3244337)) (node (node (lf 121508719730837) (lf 1135026961187029076) (lf 121508719730837) (lf 121508719730837)) (node (lf 516155) (lf 1044942875622440980) (lf 516155) (lf 516155)) (lf 7852679251) (lf 3309941))) (node (node (node (lf 1105927) (lf 119853210615824) (lf 1105927) (lf 1105927)) (node (lf 3825541157) (lf 1044940127917113380) (lf 3825541157) (lf 3825541157)) (node (lf 50033618214931) (lf 1062957276816310332) (lf 50033618214931) (lf 50033618214931)) (lf 16980598971)) (node (node (lf 1204243) (lf 1116987273641295912) (lf 1204243) (lf 1204243)) (node (lf 131403384938639) (lf 1062972120894373958) (lf 131403384938639) (lf 131403384938639)) (lf 68725718605853) (lf 3227907)) (node (node (lf 119307817394325) (lf 9298140893534214635566) (lf 119307817394325) (lf 119307817394325)) (node (lf 66524279021593) (lf 1044942874817134600) (lf 66524279021593) (lf 66524279021593)) (lf 15638257831) (lf 3293511)) (node (node (lf 1826977) (lf 13154902111) (lf 1826977) (lf 1826977)) (node (lf 581699) (lf 7969741127546529169444) (lf 581699) (lf 581699)) (lf 2007157) (lf 3539327))) (node (node (node (lf 22541129293831) (lf 100065759117336) (lf 22541129293831) (lf 22541129293831)) (node (lf 129204361732267) (lf 107764958707754) (lf 129204361732267) (lf 129204361732267)) (node (lf 51132995624981) (lf 1062964973934575698) (lf 51132995624981) (lf 51132995624981)) (lf 139105067245789)) (node (node (lf 1220629) (lf 1135012667535654952) (lf 1220629) (lf 1220629)) (node (lf 4362444817) (lf 1044957723592818776) (lf 4362444817) (lf 4362444817)) (lf 12987084341976450695256) (lf 3293453)) (node (node (lf 6107144219) (lf 138551351017536) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550600218) (lf 882803392895139852) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7315742795) (lf 3490135)) (node (node (lf 6509830161) (lf 1004421473286946824) (lf 6509830161) (lf 6509830161)) (node (lf 1630405) (lf 8117540260117842952228) (lf 1630405) (lf 1630405)) (lf 8121147479) (lf 1135026961187029027)))) (node (node (node (node (lf 155659) (lf 11543085072) (lf 155659) (lf 155659)) (node (lf 94569074278532) (lf 1004418175020449804) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829174300683) (lf 1098986072358944806) (lf 58829174300683) (lf 58829174300683)) (lf 66527500640313)) (node (node (lf 13624500363) (lf 85768349745180) (lf 13624500363) (lf 13624500363)) (node (lf 7315234853) (lf 1099000916973879352) (lf 7315234853) (lf 7315234853)) (lf 48934106603545) (lf 2105567)) (node (node (lf 5838659603) (lf 11543412780) (lf 5838659603) (lf 5838659603)) (node (lf 1089973376418857106) (lf 7969660047360073564168) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 8929278100447367282850) (lf 3227941)) (node (node (lf 85837127537679366701088780) (lf 9298140903429819285568) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139100906021037) (lf 882806691966943252) (lf 139100906021037) (lf 139100906021037)) (lf 16980484269) (lf 3309929))) (node (node (node (lf 2483134469) (lf 16643981328) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1004421474092253204) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15906611397) (lf 891820490707484728) (lf 15906611397) (lf 15906611397)) (lf 136904835801273)) (node (node (lf 11611119757) (lf 963856087936303132) (lf 11611119757) (lf 11611119757)) (node (lf 846771849111306380) (lf 127556503724136) (lf 846771849111306380) (lf 846771849111306380)) (lf 104576584825608357357895706) (lf 8658034801)) (node (node (lf 84628054144109948558278664) (lf 1116987273641852972) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9076653869361651826838) (lf 7969822176946659196936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1892455) (lf 3506487)) (node (node (lf 8117414157133615939732) (lf 138546787516500) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564855) (lf 8117540251321749930004) (lf 1564855) (lf 1564855)) (lf 8255332403) (lf 3449251))) (node (node (node (lf 4764917767) (lf 138546787385360) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999397) (lf 1004403883113906214) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361377491) (lf 9002983988851651575868) (lf 133605361377491) (lf 133605361377491)) (lf 16846119099)) (node (node (lf 5570256915) (lf 864786790262095912) (lf 5570256915) (lf 5570256915)) (node (lf 1071961176664227982) (lf 1004423676739420234) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 68725718556701) (lf 3318163)) (node (node (lf 101715631349897) (lf 12214501430) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614297241) (lf 8707854069482969071624) (lf 136901614297241) (lf 136901614297241)) (lf 16577781927) (lf 3293515)) (node (node (lf 1826971) (lf 860264503768612872) (lf 1826971) (lf 1826971)) (node (lf 1630403) (lf 9002758795676143108132) (lf 1630403) (lf 1630403)) (lf 112434676557187077582389332) (lf 1597480))) (node (node (node (lf 9740061028098481635332) (lf 117657945423896) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8633913991695816810658) (lf 1044940128319766570) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327403610133) (lf 1062968272469459032) (lf 64327403610133) (lf 64327403610133)) (lf 139104664527069)) (node (node (lf 10182981046451145187346) (lf 7516880936) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7583834153) (lf 1044957723861254236) (lf 7583834153) (lf 7583834153)) (lf 12987084341976450662432) (lf 3227925)) (node (node (lf 12550643867) (lf 917588) (lf 12550643867) (lf 12550643867)) (node (lf 102816351084699) (lf 8560136003903971360780) (lf 102816351084699) (lf 102816351084699)) (lf 7181262891) (lf 3391835)) (node (node (lf 12953329817) (lf 1062954524547579912) (lf 12953329817) (lf 12953329817)) (node (lf 1908935) (lf 8560280132286187012132) (lf 1908935) (lf 1908935)) (lf 16712130803) (lf 85764591550480)))) (node (node (node (node (lf 1138821) (lf 11677319184) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1044957718492545036) (lf 1368103) (lf 1368103)) (node (lf 1810635) (lf 1062957275608350762) (lf 1810635) (lf 1810635)) (lf 113643749955257345633878072)) (node (node (lf 80999653353768227677749252) (lf 95667980976156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59927477723173) (lf 1062972120223285308) (lf 59927477723173) (lf 59927477723173)) (lf 66526963769429) (lf 2056415)) (node (node (lf 12282175639) (lf 136350985551916) (lf 12282175639) (lf 12282175639)) (node (lf 31339772698647) (lf 6125057697579801018376) (lf 31339772698647) (lf 31339772698647)) (lf 7047258149) (lf 3162407)) (node (node (lf 103914386186389) (lf 981902372551442516) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472861) (lf 882808890990231572) (lf 139101174472861) (lf 139101174472861)) (lf 16040943791) (lf 3309933))) (node (node (node (lf 11074084997) (lf 119852807913488) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174565) (lf 1099000914557960212) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028197556295) (lf 1044942878038360120) (lf 61028197556295) (lf 61028197556295)) (lf 9187586568371679461560)) (node (node (lf 3154239499) (lf 1134992876326518812) (lf 3154239499) (lf 3154239499)) (node (lf 1062952877763625100) (lf 134153573490804) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 9224371956933029609626) (lf 8657838145)) (node (node (lf 84628054252200188107194376) (lf 11677630510) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35737953558553) (lf 7748479262460251439112) (lf 35737953558553) (lf 35737953558553)) (lf 7047274535) (lf 3506491)) (node (node (lf 270359) (lf 9298140915524447191126) (lf 270359) (lf 270359)) (node (lf 96718788228421268288241696) (lf 9003056024455457079316) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16443662547) (lf 3391869))) (node (node (node (lf 11208302727) (lf 774702701744554008) (lf 11208302727) (lf 11208302727)) (node (lf 7046766601) (lf 1004413778718703654) (lf 7046766601) (lf 7046766601)) (node (lf 981902380672499858) (lf 990900782826750022) (lf 981902380672499858) (lf 981902380672499858)) (lf 70926889558109)) (node (node (lf 12013707411) (lf 688168) (lf 12013707411) (lf 12013707411)) (node (lf 4362461225) (lf 1062972121162809418) (lf 4362461225) (lf 4362461225)) (lf 138553297944732) (lf 3227913)) (node (node (lf 6789122479188201341064) (lf 12482936890) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136351858475160) (lf 882786900220477452) (lf 136351858475160) (lf 136351858475160)) (lf 13282196226605860044900) (lf 3539279)) (node (node (lf 1826959) (lf 1004392885984198664) (lf 1826959) (lf 1826959)) (node (lf 1613957) (lf 7969822192339821985828) (lf 1613957) (lf 1613957)) (lf 13724936103172250566740) (lf 917571))) (node (node (node (lf 2885787659) (lf 138548666662936) (lf 2885787659) (lf 2885787659)) (node (lf 1417261) (lf 1004411580500721714) (lf 1417261) (lf 1417261)) (node (lf 48934106587159) (lf 1098999268511744092) (lf 48934106587159) (lf 48934106587159)) (lf 9445872513900345131228)) (node (node (lf 86321931657363) (lf 1117010363385823272) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124835161132335144) (lf 1062977070374420584) (lf 11216124835161132335144) (lf 11216124835161132335144)) (lf 876647) (lf 3424537)) (node (node (lf 12550627467) (lf 14630518874) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 1062957273595084812) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16846250187) (lf 3440993)) (node (node (lf 352291) (lf 860277698176778252) (lf 352291) (lf 352291)) (node (lf 15637995657) (lf 882803394639970342) (lf 15637995657) (lf 15637995657)) (lf 16577880279) (lf 1116978477548142608)))) (node (node (node (node (lf 1204359) (lf 12482723856) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1004392886789505044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15906463941) (lf 1098986073164251186) (lf 15906463941) (lf 15906463941)) (lf 136905775456441)) (node (node (lf 9887652997285959254020) (lf 10469670940) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130303739125925) (lf 111063829307466) (lf 130303739125925) (lf 130303739125925)) (lf 12691900403601495457816) (lf 2023615)) (node (node (lf 12282159239) (lf 864785693971841068) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957927) (lf 8117306057544056471560) (lf 101717107957927) (lf 101717107957927)) (lf 15906709733) (lf 3195179)) (node (node (lf 121506840682645) (lf 1135024762163740756) (lf 121506840682645) (lf 121506840682645)) (node (lf 1135012671898730652) (lf 909834886801080340) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 7584194665) (lf 3482023))) (node (node (node (lf 11074183301) (lf 138546787287056) (lf 11074183301) (lf 11074183301)) (node (lf 2751782921) (lf 1004411579561197604) (lf 2751782921) (lf 2751782921)) (node (lf 1728595) (lf 8560262128882793775160) (lf 1728595) (lf 1728595)) (lf 8255135803)) (node (node (lf 9346855575561) (lf 11543085096) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026049810471) (lf 1004418178912763974) (lf 61026049810471) (lf 61026049810471)) (lf 68725987057755) (lf 141304157634752)) (node (node (lf 101715094462601) (lf 864786793483468846) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524279136281) (lf 8707709954294892953608) (lf 66524279136281) (lf 66524279136281)) (lf 6912794663) (lf 3506497)) (node (node (lf 1319067) (lf 1135026961187078234) (lf 1319067) (lf 1319067)) (node (lf 1153027620231151800) (lf 6936723459416915230756) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16846315731) (lf 3383707))) (node (node (node (lf 11208417415) (lf 83569326489624) (lf 11208417415) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 1044940128051331110) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51133264076883) (lf 1098989372907094090) (lf 51133264076883) (lf 51133264076883)) (lf 68726792364093)) (node (node (lf 12013756563) (lf 16643981352) (lf 12013756563) (lf 12013756563)) (node (lf 7583834159) (lf 1044957723190165586) (lf 7583834159) (lf 7583834159)) (lf 778327) (lf 3178765)) (node (node (lf 7969822190145161576584) (lf 119859653066816) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33539064487979) (lf 6272631652368769122316) (lf 33539064487979) (lf 33539064487979)) (lf 16712016103) (lf 3342675)) (node (node (lf 4362346525) (lf 107764958429192) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504384708614) (lf 8560136017098110894116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 138555110105330) (lf 136347495596067))) (node (node (node (lf 5033517067) (lf 83570400591896) (lf 5033517067) (lf 5033517067)) (node (lf 7315234859) (lf 1062954527366152242) (lf 7315234859) (lf 7315234859)) (node (lf 103367511432038939215052822) (lf 9002983994349209714758) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9445872510601273245884)) (node (node (lf 85772108734610) (lf 136347495825448) (lf 85772108734610) (lf 85772108734610)) (node (lf 11289668611578869858322) (lf 6936606350433440595976) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1892581) (lf 3490077)) (node (node (lf 1286173) (lf 16912449632) (lf 1286173) (lf 1286173)) (node (lf 68723839311931) (lf 6125057704176870785044) (lf 68723839311931) (lf 68723839311931)) (lf 68727060930661) (lf 3539297)) (node (node (lf 1400995) (lf 1004396184787566604) (lf 1400995) (lf 1400995)) (node (lf 15638143173) (lf 8707691956389057855526) (lf 15638143173) (lf 15638143173)) (lf 16577650871) (lf 102258474024976))))) (node (node (node (node (node (lf 548869) (lf 136347495235600) (lf 548869) (lf 548869)) (node (lf 10773348921001831055364) (lf 122608700981260) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1908873) (lf 972885282792341542) (lf 1908873) (lf 1908873)) (lf 66528306077753)) (node (node (lf 13624270987) (lf 10469310492) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964941) (lf 1004413779926663224) (lf 59926403964941) (lf 59926403964941)) (lf 1777753) (lf 2105595)) (node (node (lf 1677910023) (lf 783720900679024684) (lf 1677910023) (lf 1677910023)) (node (lf 837769598262853778) (lf 6789068426640514777096) (lf 837769598262853778) (lf 837769598262853778)) (lf 1990891) (lf 3522847)) (node (node (lf 51129237020685) (lf 105560633147456) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557187757) (lf 882796796362145812) (lf 106115557187757) (lf 106115557187757)) (lf 13429788193594314358828) (lf 3211625))) (node (node (node (lf 1409359877) (lf 14630469648) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 122608701046804) (lf 127005875364007) (lf 127005875364007)) (node (lf 1941725) (lf 7969840217733447778360) (lf 1941725) (lf 1941725)) (lf 136905641238713)) (node (node (lf 95118293049477) (lf 138548935098396) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812884133) (lf 122610043617368) (lf 130304812884133) (lf 130304812884133)) (lf 1794139) (lf 8658067577)) (node (node (lf 48929945329673) (lf 981879283209945132) (lf 48929945329673) (lf 48929945329673)) (node (lf 7010591510958326464662) (lf 8560036922513145774088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16443547845) (lf 3162419)) (node (node (lf 121508719730829) (lf 7516979284) (lf 121508719730829) (lf 121508719730829)) (node (lf 516151) (lf 1062957274131955732) (lf 516151) (lf 516151)) (lf 7852679219) (lf 3342709))) (node (node (node (lf 2617319431) (lf 119854284357648) (lf 2617319431) (lf 2617319431)) (node (lf 2751766537) (lf 1062972118612672548) (lf 2751766537) (lf 2751766537)) (node (lf 102158438020456222141603906) (lf 8560199080687033729084) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16846315739)) (node (node (lf 3422724115) (lf 11677319208) (lf 3422724115) (lf 3422724115)) (node (lf 855780147877691534) (lf 1099000917913403462) (lf 855780147877691534) (lf 855780147877691534)) (lf 68725987057749) (lf 3252619)) (node (node (lf 101715094446217) (lf 95665028595758) (lf 101715094446217) (lf 101715094446217)) (node (lf 11511056563710617518104) (lf 1062957273326649352) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 16040911047) (lf 3162443)) (node (node (lf 1269911) (lf 122608834625599) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 8117315080136474017828) (lf 614467) (lf 614467)) (lf 68727329415253) (lf 1335312))) (node (node (node (lf 22541666230281) (lf 102264782405656) (lf 22541666230281) (lf 22541666230281)) (node (lf 102815948431499) (lf 122608701227050) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135158293) (lf 1098993770953605202) (lf 64327135158293) (lf 64327135158293)) (lf 139105067245757)) (node (node (lf 46731190542357) (lf 6443089960) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583834157) (lf 1062972122102333528) (lf 7583834157) (lf 7583834157)) (lf 12986944728738600517664) (lf 3326221)) (node (node (lf 6107389979) (lf 14362001492) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648939) (lf 9002812825677532119052) (lf 103916399648939) (lf 103916399648939)) (lf 7315742763) (lf 3539287)) (node (node (lf 6510092321) (lf 1004423672310235144) (lf 6510092321) (lf 6510092321)) (node (lf 14564253893) (lf 8560262117887677497380) (lf 14564253893) (lf 14564253893)) (lf 8121147447) (lf 83565568262160)))) (node (node (node (node (lf 286739) (lf 819749693805658128) (lf 286739) (lf 286739)) (node (lf 125355869642914) (lf 1004421473555382284) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175328519691862294538) (lf 8560262118987189125158) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 113643749955258445950812216)) (node (node (lf 7453250302387237781643) (lf 1134992876326158364) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315365933) (lf 107764958855228) (lf 7315365933) (lf 7315365933)) (lf 66526963769431) (lf 2105535)) (node (node (lf 5838921751) (lf 119858310889516) (lf 5838921751) (lf 5838921751)) (node (lf 8929061901273685835922) (lf 8117233999950018412552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1876069) (lf 3260709)) (node (node (lf 85837127663781805736280084) (lf 1135012667536048192) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021021) (lf 7453313349478921994260) (lf 139100906021021) (lf 139100906021021)) (lf 1135037413930598572) (lf 3342697))) (node (node (node (lf 2483200005) (lf 16912449552) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 1004423673115541524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832672909) (lf 945863686236028984) (lf 14832672909) (lf 14832672909)) (lf 9445854497302812360920)) (node (node (lf 774704907278172292) (lf 981870486714220572) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062952877763674276) (lf 127558315704424) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 121510733439131) (lf 8658034785)) (node (node (lf 84628054252200188107210772) (lf 1135001672419770412) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9076653868811560468630) (lf 8560117987306438590472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7449944167) (lf 3277113)) (node (node (lf 8117414157133615939724) (lf 1135043453861691476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564847) (lf 8560262109091584475156) (lf 1564847) (lf 1564847)) (lf 7718199347) (lf 3506553))) (node (node (node (lf 4765048839) (lf 138546787516432) (lf 4765048839) (lf 4765048839)) (node (lf 57727112224777) (lf 107764958674982) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410953375891) (lf 8560280145480326545468) (lf 120410953375891) (lf 120410953375891)) (lf 9298289549712696230074)) (node (node (lf 5570453523) (lf 12214255656) (lf 5570453523) (lf 5570453523)) (node (lf 4362461229) (lf 1044946177043005514) (lf 4362461229) (lf 4362461229)) (lf 16980353243) (lf 3326211)) (node (node (lf 119307817394313) (lf 12214730806) (lf 119307817394313) (lf 119307817394313)) (node (lf 136902151184537) (lf 9003001974662858768392) (lf 136902151184537) (lf 136902151184537)) (lf 15503777959) (lf 3342667)) (node (node (lf 1237135) (lf 1004379691844468744) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 8707628904894762926116) (lf 1663171) (lf 1663171)) (lf 13724936103172250681428) (lf 6442999848))) (node (node (node (lf 10268778631) (lf 119856968712216) (lf 10268778631) (lf 10268778631)) (node (lf 8633859947400709554314) (lf 1062954526829281322) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327672045589) (lf 1098997069488488536) (lf 64327672045589) (lf 64327672045589)) (lf 139104664527037)) (node (node (lf 10182981044251920580612) (lf 136347495596072) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7583637521) (lf 1062972122370768988) (lf 7583637521) (lf 7583637521)) (lf 843877) (lf 3277077)) (node (node (lf 14698127515) (lf 16912449620) (lf 14698127515) (lf 14698127515)) (node (lf 7010609527555859234970) (lf 945863683283238924) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 15906726059) (lf 3318163)) (node (node (lf 105563922071704) (lf 1062972116733624328) (lf 105563922071704) (lf 105563922071704)) (node (lf 1630345) (lf 9003001990056021557284) (lf 1630345) (lf 1630345)) (lf 16712130791) (lf 10469212176)))) (node (node (node (node (lf 1204357) (lf 95665028186128) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 1062954524816015372) (lf 30239724216359) (lf 30239724216359)) (node (lf 1941707) (lf 882808893003497522) (lf 1941707) (lf 1941707)) (lf 136905775554793)) (node (node (lf 9887580933094851559428) (lf 6862972507520915324956) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 59926403915789) (lf 1099000917242314812) (lf 59926403915789) (lf 59926403915789)) (lf 53332287332377) (lf 2056383)) (node (node (lf 14429659287) (lf 138550008840236) (lf 14429659287) (lf 14429659287)) (node (lf 30239992635415) (lf 6789140484234552836104) (lf 30239992635415) (lf 30239992635415)) (lf 7852630117) (lf 3211559)) (node (node (lf 121506572230805) (lf 117654187327572) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100905906333) (lf 7453331363877431509012) (lf 139100905906333) (lf 139100905906333)) (lf 16040911023) (lf 3342701))) (node (node (node (lf 13221568645) (lf 6443139088) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 1004393987374891044) (lf 22542605918217) (lf 22542605918217)) (node (lf 43435743043599) (lf 1062957276547874872) (lf 43435743043599) (lf 43435743043599)) (lf 9445854497302006923448)) (node (node (lf 11745222795) (lf 981870487116922908) (lf 11745222795) (lf 11745222795)) (node (lf 1433647) (lf 134155385471092) (lf 1433647) (lf 1433647)) (lf 9224371956382669815962) (lf 17249050873)) (node (node (lf 84122774184073) (lf 11677859886) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524816023607) (lf 7969840191345168711688) (lf 66524816023607) (lf 66524816023607)) (lf 7449927719) (lf 3522875)) (node (node (lf 221207) (lf 1135024762163822678) (lf 221207) (lf 221207)) (node (lf 106115557171361) (lf 9003074038853966594068) (lf 106115557171361) (lf 106115557171361)) (lf 16443662515) (lf 3416479))) (node (node (node (lf 13355786375) (lf 10200875032) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999369) (lf 1004418176765280294) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089988771729391762) (lf 1062958376864809030) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 68727329366109)) (node (node (lf 14161191059) (lf 14362001448) (lf 14161191059) (lf 14161191059)) (node (lf 3154452497) (lf 1099000918181838922) (lf 3154452497) (lf 3154452497)) (lf 1826911) (lf 3260681)) (node (node (lf 7969714099905612644488) (lf 12483166266) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1116998273120780440) (lf 8559955859918876213260) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 108807751488355205487820840) (lf 3162451)) (node (node (lf 8191210140627507527822) (lf 1004393985495842824) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 8560118002699601379364) (lf 1630279) (lf 1630279)) (lf 139104933028083) (lf 1597552))) (node (node (node (lf 5033271307) (lf 864774697781821464) (lf 5033271307) (lf 5033271307)) (node (lf 3020251173) (lf 909832140035276850) (lf 3020251173) (lf 3020251173)) (node (lf 65426781003847) (lf 1062977068562481256) (lf 65426781003847) (lf 65426781003847)) (lf 9445872513900345131196)) (node (node (lf 86321931657349) (lf 7516979240) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466419) (lf 1099005867393450088) (lf 1466419) (lf 1466419)) (lf 942183) (lf 3490073)) (node (node (lf 14698111115) (lf 14630649946) (lf 14698111115) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 1098986070614114316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16846250155) (lf 3473761)) (node (node (lf 417827) (lf 1004392886252634124) (lf 417827) (lf 417827)) (node (lf 1777861) (lf 882806693174902822) (lf 1777861) (lf 1777861)) (lf 16577880247) (lf 1134992876326060048)))) (node (node (node (node (lf 1204363) (lf 12885426192) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 1004396185324437524) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14832722061) (lf 9002920932959310135346) (lf 14832722061) (lf 14832722061)) (lf 141303956283625)) (node (node (lf 9887652997286160605188) (lf 117658213859356) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 103915460059277) (lf 122609104093258) (lf 103915460059277) (lf 103915460059277)) (lf 16711885015) (lf 1958111)) (node (node (lf 14429642887) (lf 963864884029325356) (lf 14429642887) (lf 14429642887)) (node (lf 101717107859607) (lf 8560027915313891016712) (lf 101717107859607) (lf 101717107859607)) (lf 16443580645) (lf 3309867)) (node (node (lf 103914654638221) (lf 119853210615892) (lf 103914654638221) (lf 103914654638221)) (node (lf 1135012671898615964) (lf 945863683820109844) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 8657969261) (lf 3178869))) (node (node (node (lf 13221666949) (lf 117654187327504) (lf 13221666949) (lf 13221666949)) (node (lf 7046766631) (lf 1004413778584485924) (lf 7046766631) (lf 7046766631)) (node (lf 50033618231379) (lf 8707836081472738623544) (lf 50033618231379) (lf 50033618231379)) (lf 16980599027)) (node (node (lf 18143082815497) (lf 819749693805658152) (lf 18143082815497) (lf 18143082815497)) (node (lf 96218744414351) (lf 1004421477447696454) (lf 96218744414351) (lf 96218744414351)) (lf 53332555816989) (lf 3162371)) (node (node (lf 119307280507017) (lf 95665028497454) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953443865) (lf 945863683014803464) (lf 35737953443865) (lf 35737953443865)) (lf 16040927463) (lf 3547567)) (node (node (lf 1319063) (lf 1135026961187209306) (lf 1319063) (lf 1319063)) (node (lf 9445602264933595545760) (lf 882796797435887652) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16846315699) (lf 3441023))) (node (node (node (lf 13355901063) (lf 83570400231448) (lf 13355901063) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 1062954526560845862) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327403610195) (lf 972892981387001938) (lf 64327403610195) (lf 64327403610195)) (lf 114852675792889672658419804)) (node (node (lf 14161240211) (lf 16912449576) (lf 14161240211) (lf 14161240211)) (node (lf 7583686673) (lf 1062972121699680338) (lf 7583686673) (lf 7583686673)) (lf 778319) (lf 3195149)) (node (node (lf 7969822190145161560200) (lf 12885688384) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33539064422427) (lf 8707601870102859120652) (lf 33539064422427) (lf 33539064422427)) (lf 16712016101) (lf 3359063)) (node (node (lf 6509830173) (lf 122608700948488) (lf 6509830173) (lf 6509830173)) (node (lf 15503909063) (lf 990899681167638564) (lf 15503909063) (lf 15503909063)) (lf 136355885498596) (lf 138546787287075))) (node (node (node (lf 9597722763) (lf 1116976278525345816) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 1062972119552196658) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061571270) (lf 9003002018643323879512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1056887)) (node (node (lf 83572884127876) (lf 138546787516456) (lf 83572884127876) (lf 83572884127876)) (node (lf 11289920813158002606098) (lf 882782501905465352) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1925349) (lf 3522845)) (node (node (lf 15944730714125) (lf 16643981424) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860061) (lf 882795696850501652) (lf 68723570860061) (lf 68723570860061)) (lf 110016824881924623630630956) (lf 3162467)) (node (node (lf 1466531) (lf 860285394758287372) (lf 1466531) (lf 1466531)) (node (lf 14564237449) (lf 9002839861568947552294) (lf 14564237449) (lf 14564237449)) (lf 2039929) (lf 105557411561488))))))
set_option maxRecDepth 524288 in
private def p18930 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c0638381ba8d9f1c040dd40118d9e0042365c6cb00211b1636280108d7f1afc0084363874a0d8a1b2c3a506c911ee26e847a88fb137423e443b89be10ea207c3c7081d112e1e4844a89d3136427444e589b21392273c4d909cd32562708c949a2f07ec68b4cfb89c633ea689c3ab1a25347e1e88d1e99df07e4677420d83f2083203ec56d00f933562e08cd4996b146465a410383f2040a662c3c5198912c601e878685930ebc164421183f20842107c1f9041d09ae0fe826a84df07f4137426d83fa09b2208c4e109610f3e1e784108bc707fc2f14329875a0ca2196c3ad06590cbe1d6832e88a70f44229437787560dda1b8c3ab06e10dbe1d5836e845f07ec117423183f608c2183c1ff060d0c2e0ff830a88b70f4422d445587a21152114c1fb0451121627184848907138c241448189c61202193c3ad064d0cae1d6832a90770eac41d430f83fe0c3a184c1ff06110c360ff830c84e707f4139445987a2116223fc4e308fd0ef61d483bc877f0ea41df43bb87520eea25bc4e1096d12ce27084b2896b138425a43e3879a0f8a69bc34d1a6d1db6250876c9a4f14946934d1587a23452138c1fd04e1352e2948cd699e707e46794ce783d6339a64fc4e3193d06ce0ff81b2994b0eb46524d49825e351e3ba86f58f5a1bd22a4c03301fe00cc68d42cb845208bc2a482ca9a8b2d8c11785450815350e16380b900e51c0e38181ba9a7f147c2b089638a0a176a3b2c77b0ec92456130836e91bb258c69f88dc905b237441689149a8305b40d4482d85c220b2115c2290456004c27e821092ff237441682ef12fd34fe175882c9a7b07b41e04d3b8de21e9269cc059016e08b21f1c0610a9e0f8a05bc0b9016e008269bc3ad0be604541954c6398c6117c2368b9e98c7317c2338ba088af0f4422b476d822e34a23b0c46718c512ae35784dd095610fc3b5876d0f7a1edc3b8876119d606d423d4d3383be1df40c786ff8e7e1bfa255c1670c7a10fc25544ed89b213b2587c495091623ca580c3ad022a0c9a4c5c7750f571eb43d5498989b2077c26484e8930f261c4c4843f13152bee6998b010312062c57d4b01961e06145804d358a8a1582699cb0915fa061c59c4d3180aa00cc0394d2f975231bc2308c669a5b1a24348867488af170422b4d2b82d602840d44d2989c617e41ef848288af038422b4d2780760aa4647437387560dca692c0351a47015403947218e761c82690c1c503a6055268fc0d708b134762a68d169a3700740394d1989c6129268bc055045d345627084e308a515362a685490d450bfe0fb82fe9a2719141b942858ace07d41428cba9a230f4422b4d0f8a6601242ad806d1a1b1e3436cc76f0db1342e0fd854504550dd61d583749a130eac32283749a0f05b40d742718af2023413842cd875e0b32402c3a903d60eea109c1f90a52084a3ffc0c10ff31fe43ff82dd100934161648d038b2e1654286449d88e21272680c1f500ea097a67fc3e3081533f634886870c6d33ee08b848099f30eac2d985b706ed33de0de81c702ad01f60fa807d04bd33d60fc82a519dd33ce2958041042133c629485da8de31dbc378420d80760832677c03b042533b633885dc8de71cec3794b638a9e2d8a675c49509d133a635c867899cf0e5435c83c099cb136435884ea8e53145c3944ce38b4e11b406380ef05fe338639386ea99bf190435b86a299bb0f3427183e299b7187431586a299b301f412e47278f621c9a66bc1f9007a08420afc247047a2efa0adc15b037e057a66ac0e108b50c661d3831899a714846474cd1879a016c1f1418d89b213ac0c68ccf8ee61bee3db86fa8c83190431f850c845b07ec1164b6383f62d8a1e1c3a90d760d2c1e14ccd87520f0a665c51f0c4e15823bcc77b0ef1332635d863f0bae0e4c33b41b38b82038418541b1836206f40d94cbb89f632ec2c24cc78a2a081a662c53d009e0f72661c20500d61b4e38586398f661b4a31ac6390d1218d2660ccb10e1932fe0f8824f040d32f612782048f27195c2c246c78d8e1e4c2c04cbb8f221ec43bf4cb98b3a160265bc3fb186132d60f8802d052e0822659c5650b0132c63d48792995f06640574cad833e02ba655c6590ba532a62ce8558994f09241024ca58bfa04841954b6b884a2daa0a0c141026e075a651c467019203c2650c51b0411327e2fe8121090132760ef81bb09d21c043de8770993703c464cc70f0ddf1e643774c978c2e187c35146f78dee1dec3d74c958c8612ca081c521041d03f6081801701f9161e04180ae8b07161c2788582990f15942c240d38a1a16642d986a281a3034c06881d68f0f07e410647158f0e1c5233ec3af059519ee33d86870cf91d1e0ff8c868e8b1dbc3a247418f621d1a360c6c10e811e1e3d887848e371ec438d475b800a00042b3825c8e5319642c246c98d921d6a361c6c30f0d1c5e38b87b30e511d363d98716858f0ebc16346cd8d9a1d32649c7170f661c72648c7b10e29323e0fc8212991b14d42ad4c8b81ae0402374c79d0dd1047e08d811f0041046608e811900413226089811100410f061d483c096c70184117483b871207ac1e045e381aa0c2a2eec5e30a02177241bc28d051609dc5b14833907620dc2478832990f03542db830a990b07a408a815c990707040e481ae840b07c41024c81807204021dac1e70769) (ReplayFast.packedGroup 6 0x37ac1354335866a233a705c04900d93826009801d01fd381e33785e09b870eb41d48dc29c0b0124092806c9c071c2c3618ca884630eac1d683af06120c1c282801d046138061d583ad156a25645384083810609ca6ffc07501311cee389873a9bfb0eac1d78dfb8af202341394df980521cea6fbc56709f526c624d89b09be3144c6f84d778a2a35dc39d49bb892226ea6fac6d3040937ce1d683a906a137c62d38de69bdf1b2c3884061875a0ebc2a78061046137b60178125193137ae281801b046137a603b809c9bcf181423685d09bcb0eac1d68de381c217041874dd787560ebc6eb4d6787560ebc6b34de181de34ec2e84ddf83420e626eec96105b624da6edc511197125662db830886f70dec4ac4a5f9afa027252ec0c10131293e370870c9137293c1fc8a4f14ba0ebc1d4842314be16744b0893705b620aa44cc89b11320df44534dd98c0a25fa6ebc08304d50bee17d84fa8aaf1c2c361870d19621454146859d0aad32660778c990e75155e2c084f50aad37560178dd381de32641034dd181ae03fa6e7c2090ba21e643874dcd86120c1c6e5c5011b93005c1084dc39b860d4a6e3c5a70ba1371646a833312b5347e2da8d1e866b0cd4199833910d10cd642b833511a5370e34783ad0d3a0ea4318862f02960d426e0c0351b7f14a41084dbd875a0ebc6ddc055045111ee249847a9b4307040e48da09b7307f40fd82c89b6f114424245bb8b7e16ea331c63b0cc5364e01080b71b2536d608b81569b6707b41dd47c58d561f121b1c1630c760d8a2f2c391078111ee08585e508f52cbe26588f08f371aec66646ff86fe1bfa341c68304aa091c5eb4683965e092458b45a18eea1ddc3d5879b0c261a0c2d04d13867a344a18dc33d0212179c18d4289851e0a245f84db1892612644cb47af8bca36b43d787790eca13b40da847a8f7f078c3df4daf83c604ca6d6c5e50c1d344e0848d1282d305a40d440db81be036c0eb4dab8d623602689c6af03c6126c3df4d09875605b40eb463d82da0dd22f5c38f1a11059e31e8166863305b4689410f821e17ac0dd872d063136a605c82250599369e364844a9b4b00c40574da3808e088a37ec6fd031d341e056838b1a0d368605681a89b3f03541834d9d8242120a6cdc11709051f1627487c50cc134763558d1c9b3302dc1664d97803a03e2256c4ad03211bf637e87348dff058c31d86ff032136560a580fc9b27098c33e4d71887610e42998d71081d06f61c381bc998f00cc66380209b23331c0394d8f8f8a13a26c6c51f0bbd36060ef849701ce36044c44d8b822a05626b4c529041d1ee63c3820f002a13fc13741bd8f7209841e081bd038235a26c4c1c107811d7e3af877109d9361e112830300410d960b183649b0b05a40b5802086cb0dfc1b24d8382de06ba684c16d1a1136066a381349aff1a2434886789afb1b9c3cb45bb8b761a8a6bdc1eb1a0d084e01e82129af300f46474d778ab61b0c3854d75879e10ca6b9c68b059935c636687049adf16c42ef459386fe164a6b6c4cb0d56136a6b5c6b91a791ee613086870d160dd40e487b89ad31ee4349837486cb18ec1b24d678ade09b23c0c0f701ea00823b1c7810ec611f23dfc4ed1a8e04ca2f4c1190659164e31d8163074a132c35581df09b21dc43b987310df61e8c1b28363031e064433186610f7e01d42b385a7018e16043c8871b0e4e13ec12e82ff0bd2164c3bf4d65822a0caa3dcc2610cf91bfe33184ad8dfe1ee20b3c1670959358e0e081cf02ad358608a832c9abf01541164d5d845a0cba68ecd1d09b5356e2a2822c9ab314941074d578b2210e26aac519052e32d466085849aa705e432684b49aa31a642414d4f806a08426a6c03519c53516152820c9a730e1c1864d2f839e057268ec6630f8b1e8c3b9473d8f8a1cf2682c7210e0d33ae01e8ce38a42084266cc1eb1999331e028805303ad32b628e8560994306ec3c14c9d803601ca631c51d1a69245601a87868f8b1de426d477d899613a239bc7370ef91f0e07085c106191f06009801d02011efe33085170cc51ef626c8c9c859707ec16547b783f63512255c5e509551ed61d78d048f6707ec68e47b183ee338a0c6c1df03191eb60fd8d388f53318c697479d8d5e33aa3c9c5170f251dee1d589148edf15b466c473f805e328239dc1f1198d13ae0188cac85fb07dc17e420183e2080212dc1f504b5097e0fa825e84bb07d412e44db89b213aa1eec3c507b90c6e1d3831a844707cc111421f83e6087a110c1f3044108760f9821c840f07c4103420383e2080a104c1f104110c060fb8300876b0e8c1da4449879211221edc3c507b5111e1e48446895b136c256443989be10e2380c73f0e011cde39f873683771dec0dd46fd8ef61bf2008c73b00211c4e39d87128dcf1cec37346db8e761b6a365c76f0d951da63b787688dcb1dbc372479b8f3a1e6a3a9c79d0ea51d8e3d687628f471edc3da47338f6e1cca3bfc7bd0efd1b3e3de86ce8ed71ef43b5475f8f7a1d7a3a8c7bd0ea11cc63de87308f331e643d147398f321ce2397c7990e5d1d263d487488e4b1ea439246e18f521b82391c7b30e4513ee3d884fa8d7f1ec435f47578f621d5a342c7c10d091eee3e286848f071f0c34247818f7e1a123bfc7bb0d0913ee3bf84fa8e0f1e0c27d47058f0213ea0ddc7050375)) (q (ReplayFast.packedGroup 6 0xb744a2457989c202360468579079d330606a8ca18b6e0c3223cc67109a910de32884d4886b11e423b8437086a3282655ca1715b92bce5678af2995314a4677487989c221e2643c4e309c227ea43dcd3b0ba521e643c887b097e214a579caed09c221c443784bb10d52bae5688ad388262aba567c421155d26d625185dc933b138c270899d097626d255cca6915b92a9655284e312e52aa61cb8678954b2aa41778aa49553138c46b46c58dc21b12552c4e3104929f615c822094ef138c27085a30b4a283406b845a94df1e643c54a6d8a4a335a50bc4e309c2285a534c5b51a29285e06b845493f70f4466a49ed8a4a353a4e9c2a71ab1273650483e313f11e7615385251af11936326817906e9183e0f6834f1999136626c84c70b921e744c5860e9273031c2d380ef19c20c0244dc25519511fe62898de68e9f013c110473f8a8a0d5a359c4f908950a4e14986b28e4315b403a827f081e1d3c39086e70e26097404c82d704091ce60c28ca28e2f141411746b3830a326c10446978c0a15522d6c123094916a61cb82b4883f01dc04c43db8a6601241ed438593da06143d286f119450e0e2b382871a010d5e18e822e84bf14d46d14235863a0c2a0d3caa3150611743148aa6810728e42628061010629c45028a25052a00bc0638a6504be2a940d382350572087a17ec51b0b4e081c17f87270e1108d60308235047208dc5408aad06ae277210fc2fd0e12081c27984ef05fe1c5c10f42fd99221c9c4e941a794720bf45528a05098a29c403083ad07520c4c5408383034e2ad43148352834f018414a8a6503e611bc55481a7070a09d439f87090e361dbc20f8a9c870b0eac1d4839887070184502829511350bf650282fd13f5097e50283af04be24d417ec295057b299415c806084bf2894236846b156a097c55442bb8c5233b214ac29f1bad086e067821a84bf0eac1d481a70ce20e7210dc5af0895020e0418a8e8303148c2f04083940a28e451284c514e201841d583af01061a5c5324083818e00bc6fe87f901062a74558856309fe141c1e38519139a1c243898727043619440c0421b80c207cc1d785e1156a169c32c870705fe086c49c4181805e271428c8295139a1c24387870d0e361c9c39c8cb10302299450b80828303031c03083a106ba159c12d825f06020e0c1c282fd0afe0af415d807b0b5216b43598181062e32824e6c9cd00c125462b385848d2f0d7415c89308d1f01840f986970d1e0eb41d785c50cb219dc49c8cbb0436254250bc5630b09274e10f84f705fd131626289d31471284e35f86ea93f70ebc49a49d393a60eac1d683070612140428383af003e09cc4fd857b12b2018434b868f140a299467a8677151e0ae432c893893ff324411049fb940a349c55844c585ee131428d8e00939b08cc1034357875a0ea40a9862d06ad25661d583ad12b1131649e8a05144a00bc0308233139a09d4102870d19621314532829f0ff2020c5478ab10ac627d62c2865d08522aa24f6c4670b4a32aa262c061046600bc6f28aa1139a09d4102870f0f321c4437887090eae1c6c06481f305721dbc54e89d308ce169465185d30896131420f8aa893a70bdc70049cd80c20ebc1d48dd714ca09dc15c8907901624141788906927b0eac1d68d9e81070eac1d7808291370ae453247f987560ebc2b7808284630a5c1024061913608c403046c780ee12a4207406180c229c44e6806113da1fe449e85151426108c209820514fa29dc386859d0aca1b1a4e6c0610ff200b4538842513fd032e10180bd99821602030c0bd084a284c4e687f9127a145444d8061019627b410289d30e1a32c470e85670aca29a46fe8ab893db24f412487f893a724f429980cb142627343fc85151c0608123b3c09d098a321a065c0cb142e284c05e89cd0ff224f428a8249040a1c44372841315a601dc04c80c107f627b2065c423017b1fe444d89f5017a09d46f580cb04ee27ea065c28b0ff102f64fa89cd0ff224f428a81f1113601841d08a6d00c6093c10287090e221c2c36086d90d86271454c8a0513a60f142998e0b1c260f74035855b03c2042c35f80bd0196033c380876708f529b6537889a93eb273444d8a6d13ea29be6de89dc93eb24f43fc8515049e08143868cb1085627d2536c89b1c2a1fe2509c7f9051a29ba4e6c89b1b7a1fe4014802d13ba10944e649f58ff224f428a8ab11972159c2b28e1093d304a4077493d913636f470c8aad084a386449e8af31c3227d249ece1914261fe44f480290a320a5c49e8a6d159e01dc70f87090e221c343a086e51962103c04e8585098a2bac2108aac9c3f32d43fc4a6d9c321fe450982970a3227a40148dfd14da387c12382049c3f01d438886e514b924f62b3856514da37f456746df93ba009450242d185a20b9449e46398dbe18e40354e1d8a22226c2ce858104ea09f41488deb13f5386e2998558948b35f464349f588462ab24e9c9dd00922a623fcc89b1c36386451c8dbd084a274c52289f50ff108ae0fd822a9c37386c44d47f9875e0ea412a87f89c3707ec1d683af0455386644d83ad075e342a537c89b04ea37ac14582771c2a27ec2188a6e9c2f16d42864e1584ea09dc6f58a649c2701d403b8e1194ca37f454e49f5818227d2707c2b5055a15bc1394e0d901a240c16d890a9bd70eac1d683af04da) (ReplayFast.packedGroup 6 0x4322c2c51109c610fc22087e1197615ae29a85331a9611ca2b4ca3f1a962b5a298c00f00220a442988421153d14c650b84210aca01dc1e381f70a22138c551810d0b4a167465c87910e8213ec20787db087e1f82297c4e10e221c343728cb1013a161423ec17d086d11e629a80470486088223bc839108e10fc420444b8a2a32f2223cac507c62982222c1a509c211e20c1c5350a66024e51b83e3147900460078421144d003e04881c5039a024c0078a2f0356289c51a81f70d1a1a6c1fb8a2d0c5e181423485ab135212fc459400f812600440078183088e0fdc50b868d0d3613843178445089612a422e89a288971a5434684e115c211a44d189a9097a26bc2118674888b13845748ad908c61112223c0110126003c0c18a1707ee138c270844715d22b8422e8476888f07dc34a868d09c2181456c84630952108c33a89a515cd0f761ee86070c0a2a2a1eecae90c1a2a320c1c1f715ae0f740c186070c0a2a1c5658435829634621eec68d0d360fdc317418395ae285c564846303060fdc5654183942e2b2427183e5157611c44cd400f8022024c00786d4812f138c29a853314aa0f8c55d400f942e121c0fb8a9f156e2a8c28985a508c614bc202810d001e15942b680971566299c1ee8a3a801f12a41e386c70e961b343648705001e112a086c4e30a6a14cc066ca5107c62a6a04bc9c303ee1804301802d08c616944ef824f012e1cec3ae40978ad2135c2b587830eca1de4254807709c2111c225800b021a033423e809709da10d44c94097830602fc31c80968a5f2adc50b8aa308c616940fb85131386121c26b8707147607c429784f50ba21e8436182490ab514be23184a90b4a144c1e386c70e961b343cc86c90e0a1734223844b0a5e14c429986530caa04343b1470780ee144c23184a90b4a0f1c4e184d70e0e111c225800f021a1d0c363874b0d9a1e6438285cd0a5e14c429986530caa1d8a3a1c5650ada2acc1ee8a668e0f1d643ab87490f3e103c2e685650cb62acc3ce8a908dab004404981f70d1a1a6c3178a9f156e2a9c30284690b5612a4342ca17154516ae27089a28927138c52c83e3157d11de254899f091e2652239c4e314c60f8c56344458952268a008c09300220094555821387f6279a008caf1142e2b6c2d281f70436144c5668077078e024434684e30d361384239843315de15941fb862f15c6117c302899b13461f7422284710e0e084c008447388462aaa1eec525053a35e210dc4e30a6a14cc0d3ca5b07c62b02049c1f701260f740d38aaa84272b0427183e314b60fbc02389e6834f2a7c0488433043611cc23a845d154e084c202889313be00941098077034e0272109c27504260a2c51d41a788ba2a9c36e86e50e821c4436384f10ada299c4d98a3b034e0a2c10241a794d2093c12689df034e2a0c0a98d1888eb29a4551447394d211ca10dca9f14d2086c239c4a91545086e5348aa3012210cc54f81c5039a138410d81af1522062c457421b89c2138c4ca87d91322148c03b83c70f3a19bc51d85e1005a14142db8a730436033c3ae8011008a0f6466e8a9a87bb29a40fb86950d1a138c270842307ee0fec1f283dd15922b2c5668ad513762aec22e8471132e265448f84bd097e267455488ac87bb29a449083dd08e6117457389e5157e1444012853308ee1e2444d43dd95be2b644f18abd0a220094024853308ea11dc3a1849307b911de3a4847689271b543c4806d0926156a23bc6e10ecd11d61278d4b148111ce03b84e309ae1384254899f13221f644ca88351342079405985910d6211dc4e38ac5157e10ec2b2847508e61d543a986c70e021a143a580cd0b56369a23bc3c709ae11c423b89c915ce13b428885650ee21d443bf85ab1ae124865348ae315b62bbc4f38ac10a220124299847107ba1b043c2889a9127138426484cd124e16344de4721898e25e2049ca69012207140e684e1145e28a40d58a2b09521c8404988af08ba289c1fb8a2c812728a45178a69145612a42708093106a138426488448e4312a427087211242224c26489268e4312a43908a330a22159436387410f2232e2390ca150316288c1538a1d0a2a1c8250ac4e1115e22dc263858d11711c8601682a10e42287a10dc4a904351d9e658876693d7035418649bb84ea0a5c1098a3e8ecf01dc2b286c7081e1d9c13a8297042629023b3c0770ecd26ce14e821283ef2abc67a8acf15da07dc5578a6915ba33bc0fb8a6915ba117455784e309c2265425489ea9363138c4b3487b8b4a21ec65141f783ee109455741f7955e26cc50a89bb07fe26c40fb89eb88262b420fbc1f708422bb20fbc07707d22b0c1e2803707962a9409184e309c212a456e8cd5142e29ec51881f7018e00ac0c380f10dd61afc022807293772bac4f58aaf159e2bb41fb8aa515ca26c409384a9157126ce57b89b3146211b467a49b395ee285c56e845f19e926c6552868d09c61a6c2708ae50c5e26c44dd89b29363138c270849313612a965528aae957332ac5184aa588422ae456e8aa515ee2bd42bd8ad315a21a5434684e115da19d423184a9134b195c4d24ab9942e2bcc0e981c507f60fdc0ab4aa595722a9467ac3f715c92a965528cef88e20f945614ce1812207140e684e101ca061c0d584a908ca22ba57acaf508462aba45ac4e1116a269425f89aa928b))) (q (q (ReplayFast.packedGroup 6 0x106e21083f7083629a42208af108da2b8a220c46f08d62ba220dc41b08d6119456c441b95b6118457141838d1a138c34d8d210ca50336534846b08ca0fdc56c40938aa2106c0498441019a025c0c183f70925110622085510836024c32e80cd07ee025c072865503a607140e6849302ae049c2108425035621e4560444187ca0332049c4e30125106e32e8655021a154428a824f0a5a1b2420d8473088e1104225800508561612225c5a50052116c23382071ba61c3c09181270f32124c2e885ff1a31111e014851511360a343c787130895110627184468837106c32e8655049e110446a44f7884a102a20dc52d0d92197432a8029049e145427b818308ca124c06683e7083513de32e8655049e116c6f686030a6213dc32e8655049e116c0148c988a63197432a824f08b600a428a8493024e374a296c52d14d211ca296c4e309c20f4466a85310cba19541278df90e1e1e642968df109260fdc066452d8aa21c12066c4e301991106271844107c62a6c2a8852c888315441428a170d9200142c28a5114a610bc52d83e708ba124a20dca9b158210bc20d842d0b0a2aec5628297088208c222dc0c9018e116c36485c10a6113de09184f6830711b423081828cbb0fbc1fd8a9a88b7138c27080c50192116c364465b819211844f445cd803a0c2a298c4e30da913de2718629094904362998535021a1974249421b8312196c43d4183830611ca086c5330a6a043423984870b9904362998535021a060e53486c8821b086c271810d12d612444b3410d821a149c10d84f70a62060c02082108a6314d42998655043613bc2a88029049e081c38886f10db201b400587070a5b0014212858489ef1b34299853509ee14b42a883e914a6345c02a8357062233cc53a8183019e0bfc39586f10e0e14c41424707805e03ba10dc5330a6a1c1c239821b02191c1e29985350aa2117c23687050d91086e29985350aa229a4364846108ba001410d842f0b091b3629985350aa2197424986cd000a161438386c90e76117410d842f02191cee29a85330c06154436680970306093432e84930c1a1a6c346863711dd1c1e2a886cd0e0b285c14246d594ea0f8c52546cd83a6071432e80e502b214cc29a84930c0604a434d85510d1a18dc306888509c6220c244887e8d93138c52b83e3157919761fb810c8cab138c4f083e313ad194e31884a48b9b171429985350d1a1a6c2a885cc8c07138c54283e3149917363178dd9092516be1278df88b0b138c4e645598472093c4eb418389c6060a23bc5231c0d11163148434886310c46d888708863123c24d886c801f0014007842b140d003e0028431001d0a3e18e8308850b00144f98425144d025e04b8429012e00144f98d4b143607dc2228a090a6616142ac8a190a22285c506868d09c61a6c14281a51b2a18bc507860508e2117c4cd42859432286c3298a77142e28341e486950d1a138c2708a030cee0a144fe8579141615941478cbb0fca1f8c21f87de888b16142ac8a19142e28340fb869f03aa1a3427181c509c20f8c2d78a1b088a0f04166859d130e11dc16d8941127e10fc4a145af89c60f8c4fc8511142e28341e48a770b5e180c3cf86530b9a17fc3028435141d194e27086510cb213540d28a028c0714d40f9851109f614bc2b289fd0af2282a2d7c45f140e0f9c50745859402156450c81f70d1a1a6c129859d1a9618c450d860711f915662168a068a5f07d42888df6812f1a5434680970a5e15646a586748ab314bc04b80050d1a07142ac86031a8a0f042c28d4b0b5d180e5088a190cae352c50d4601815a03f22d7caf915e2197454b45ab803a02b464045858b56195c32d8a190b0a2a522d5ca1115de19645498585854a06841cf456b86160dda2acc52f012e00140fb84b10ad61564577859d130115ae34f81d50d1a071427089bf0b3a2864152829b078219f44a2898c8ab315ac2ce8a190832285c2ac456b938212ec4d6455995aa12a456f452f945e025c5198559146a195c34a868d0cea14bc51981f70b3a24bc42782e111fd156600289f3195214be5178097146600144f981f70d3e1a540ea868d038a0a9414d8a230cf219f41e0865d0b3a263c4a482db109d025e0028d27001f108c5034005800a105c00780050826289a007c097000a003c2098a3a801f15640028415082615e4533828703ea104c0fb85110af2285c2c2856b15460f242978791001d15ae2b581f68b0b159c14381f50a222a8c0868aab0792195c2d28cba8ab300142098ab28a63051c698452f8ace1c6c27d83830b5e16941ad8a7319822ada04bc005082e00142bc81f700221c34658828b0a2a104c007cab314ce159c65c4005801e001421380970ad1110e0be809c812f07dc28a802d0516004438586c30492167422080970ab111062b280770a5d004601685150516329a002c00f002214c421381f7142e15a4002800788422a8a002c4210a22001c000800509c62a7c08685650b3a0a4465c87910e8213ec20784430882266223bc4e309c211da298c00f0a62109c2b4c421156514c6008800f03ee14c450b85690b5616742c245ab9482352c57045858af6024427184e10b0a29241488445056a248c492843f125116162b28077078e144427184e1052232e43c887950e821b94207809d02fa135432885850fb626642218cbb0842) (ReplayFast.packedGroup 6 0x161e01d8586889b11342e146fd848e2c922ccc5050a0e166208ec32b0652047411646fb83f607fc194418f9316183a097c1d909d21dd43b986f50df6063c097453f8a7e1582273c36306fe058c37e412d8992039c2738d47025921ee5d8859d175d0f461e883cd08fd1d7e24b81e301ce35244c44753987a09245ea467f971208cc5c146158c2a1d7a08fc11f090518561248233181d18462da85de8c1f185433f861085c31d4c17045318a62183a43cc16f08b1217e2e48660908f021413748418b9221aa41cc5c911a9198e6c78662906f09241198b2690631aac3df481b84aa08f41238bc88ecb20dc3b246c58d8a027240bcd4909cd20460608d8082430484197480b848e2e0a3ffc8a501ce25b2170c2e11185136e69984da8e8b0d2c31847078d621c1a0dbc6b1036d1cf63a2870a8d6b1aac26384e8836f04243df418d836e06321dac6b50e7a0ed23f2c6b109c90b3e1678e0c8fc712444cc406b80d6386a3adc5e7067a184a099c6f7026505e60bc817108b11d3e4ff87088e471e443cb871b0e261d6c102470b8a7a1d3a168c0dd05a106d6391870b040904d60168dff149e0812098c135036a04c20c7c1b7031d0ba6174874b8e960b8617089128e970b8c3a542e991b60ba445e42d385a61ce23f0c25304762f223efc97f0fd60cf440d47af92fe253c19e88728f070174117476784a208ec58a47658f061eba3a1c081195d1cee3b2876685cf217c476849711ed0b4e39d8742859f0b3c17382d305c623323eecb15047e2c7a18fc05d063d1f6e58d823d17891f665c1859d17091ece5f3859d17d11ebe5e7827b16bd1e0e148827d16b90b86170882a8edf179c26c476790560b8446d42d186d20c32167c2d110620b3c40b476585c60ba617487fa8ec7126c495475f97ce08fc5e2475d80aa014c19747598d5e078c24d84ec8443324c11047458e321d14662431f863e08ba3aac02716311d4e45e874b85de2032035cd0d00d502be00f80ae8e9314a42958c7a813f027c16f82dd1021027e48282f11015026e372841e8003027c000809a8e872584172882a8e770b9c17188d28e73244c48582f110191c5e50980f08e0f042c3df43018b4e031c1804705828e152217fc0c705fd173618e85cd06ad1b6628084fd063a0d5c00e830e8197146406544dd9b72364a087c4dd021d1b5624787ae8d9b07fc6c343e18bea0f8210dc46504350a4e016829289b31a9c26c43858a2e0e122abc2490aad12ae24784aa8d9336f43d94257891e095a118c02d04611b0601782068a1300ac39c4287850e142212fc24304bd1ace2fa8db686c70dfc1b1468383be35b232ec1f50edd0ed635a83b48cab00d4669465381ca025a1cfc39b073e05b41bb460f8d0609141298b1e8a1301d42b3825c87c3142c284811f00420f84241460381a204022f2c5fd1b39150629f85410d4516b60f585e489b3125426c44b382de12ca2d1c1c7037e06aa2b8c571079d161602d81d68a630944341452d9a96335c2908dc2895316ec1864493892e13245d6443b8166164421d447b8d6e18ba23ac6bb0c1d11ce230846d08ea2ada17fc5a705fd095e35781e30ebe11ea007c00f04ae29a42398493141e2b642108551000a2b8c67084131595124e12b8a69092612a42108ada8953124c23982570aa212a4072800508422842254c09308e2154414280c51361124e049847304ae1544296845d08e212e427181c5039a14c445681ab01ca001424984a90826282a298c45d08e2138c24984bf132d14b625c847304ae29a400781c5039a1544506800501ca03140d583fb01ca074c0e2815713c6049c43c449389c61384238845d132911ce212825688b71d5c2244447869205621ebc8e9091e23aa12bc00f01260f5c2a8840b08ea003c553809309c611c46e08a3b0492235a007c55107ee111c559800f07ee111c5598257147614545348aa308e60314064802f08b6281c1498a910cde124c0178c9b040d124e270817d030e1354555445b87ee111c2158ab2888f0fdc12b8a3b021a101422389de84af0fdc2a88097018a11cc534825701262a8c0648dc113be009c22d8a83024a381436b86ef01dd116e04b8dc113be14a434f81d50c5236fc107803b140e124c22d82990cfa1ffa249ca0701ca07140e68a9103520614445447388e633cc6e0825513bd11ce1fb82491475116e34f81d50a5236fc107801305320e4c33e8cf10a0a08b2220cdc51299095e12b8a50883712a435986c684af095c1fb8a5884af294412b842513f1095e24381d3038a07342a88091000a0394062842114b606ac1fd818713ae055c0938852818b03145348441005e145420d809309c6116c55189df08ca11841278cbf15562a9c38882570db218a42d68e0a88b70314534841b15461184206c405154d0f6e271862902a61292062c441005e106c049810d09c613845288ab708ce2a8c1e88cd508aa345453980c5003e14142d18507079e2a7c1ed89df1a2e0c4412482fc87b714540f883c5009232fc38486c10d7e13ec20683da8883106c2208a3b09c6138455184551b963452225c01d0e2d110620d80e5012607140e6846508ce118451d8ab715562a9c2948dc104ae18a46768211152200ec50381a912fe061444385531149095e12b8511084e2aca12bc9df004e03946908a831a32095c09285ff1a1d)) (q (ReplayFast.packedGroup 6 0x246448d82fb0f21032e1d5800b156200446eb8a0501da027c16a82dd075e09b414885630206032c51c409f80162ac40088dd7140a0a441d783a9013e0ea40058ab10022375c5028291123903b61d7800b156200446eb8a050522240a008c00b1562299415e827d02fd002e1d780110016359c53282bd04f2240a005c01106f2070c0e583af00160a741548a65057a28140768a71127a03c651281a9030a2252076ca0506f201841d581c303960eb41d7835d12760c4c540852d144a06a40c28896801700441d583af00160af42b782a304e628140788a39005a007c030823304ea080438487110dca069c53880ff037605f407d8123028e277402380ec837728e401683af07560af46fd8de9153903fe1d783ab057a37ec54e8077078e09d41bc806103e6070c1d683a9144a34ac0c280c7012a1afc16d8219115103c600582bd0546281413a8061147208cc01682010e221b941d583af057a37ec54e80770132004454083b307560ebc15e856f04e6007c03083ad07520b7c0d38a710626260a005ca3904ea00441d583af01e229946fd856f05462a741398a05078e01dc502802d003e018411981a714e203fc100821f0e12002c648821c834f0eac1d6830681ff28141d583af12620184119802d04021c24648870b15320be446083ef13b903c61bc83ab075e09641568091098a29c41ae89308023018454780ff14ca0af400889dd008e08f4078827505560a9c50286df09de28e2078ca8f01fe29940d3827701e228e20d3ca8f01fe0af40bf40f18756070c0e583a90f3a0e6c1cc8d270ce5004654780ff057a29941d783a9002203c432a8a3904ee241a078c0ff00c209d415582a7140a28e4709802d01e104d61898a8080232a3c556813504ea0aac1538a05147200b400887110dca16345028e1307560ea4221839c826b2a3c09a8a8f01fe0af41d78a6504f6240a0bfc3af120504d61d583a9140a24546ef808281ff0a846b340f1818a013c068c3f5153103165328061057a08cc110407d81a200cc30180ff032e0502035cc6d174e1184632404b9556012c1fc81f68097084c02583e51581012e2128a110096290c2a880970056108c577804d818201aa025c04b084a2aaa025c04b11fe04d420389e680972aac02584131599012e09a89e71556012c28a804c8097284403b813513ce2aac1f48ac1078a00b414681f1040a1c440d384f10d96013c03e841d00962bc203ec0c5009b10040fb404b91ca0a3401682050e1e1e6438886f10e121d5c38d8077078a07c44e584d709e21b2c1498dd501e2174c4c6804f009a012c54981d902fe1b3c38181bb0ee21ccc396877d06360bf453c8363190e01f456d8a6b08920d9c1ec8984883b1c441f48ac1078a069c27886cb009e100407941a78802001209aca11005a0a3412380c1026a2b3403b8099034e18e209ac57914d604d428c8aab083a2bba0d3c4e3008e01240d3428d851a0a2c508428d88560a3457744f18192031c27848ff849207da472c5a70b4a13c653c8c8715b513be03a822191ca13c4277822104b92396102874f0e1213d438d825c8e9f1d3c10247c58996077c3e246c1837e33322cbc5f108fd05de1d785970d4505ce0bb81728cc3045c325c1e902ad12b625686608c8f0d3c0f683be82e705cc01043d38c8e192c28640fb802a03ea126c24d0d810f2e1e583d311fd15b626988e48a571ae41de440f8aca103a020c0410a56323a1dac1f50ad9079e0f383b4931f0eb42f986a28bf317e4241498d8a36373a4c5c5c912fd16e62de85b90d4512162fa86a30b7a121217ac299020506d60da82f49313151411745b18b6616c435149878a5217824a2ca8b1512075a2f7c5ef0bda14324a1c34d1ac119062ae855f0c8119ce33981aa9283175c23d493f8be2120a2a5c54b0d4524be67b81aa925703dc07a83af016e075c0b58780925336e401080b700aa0b32482c233048a2fea479c11502a923961cb858d0cf5238605681b081e7003c0fb40ed81820a2c4948068800703cc00180ec918b25b44ad82f1104523060f88237008e37bc10048bf848e08c2035c0490b3a144412a806a90fb0f3443e4889911223941bf88e0870b00ac1c244ab897612aa3a4c5250e9108c628c82308d67046c3594319871e0c62347c5170d1d22064828cfe90fb151c28648558d5e13a241bc13d03ad197632e89a68fc7119c5b7465d8cba21f424488808cbb125c3f1456d8ada341432e448d891a23ca40dc8bf1182215468988c4902f077c07388168fbb206c41b87dc92531b4c10049278a2a146463b4925847235da491cc3908ce30ba490cb0b1692119c59f491f9912057247bc5c111ed1d960178b0a85c31d94170490b96da0a5c5ee449381b6115213fc0e7092504d613f8134920b0f341e5840a86eb09840b6838b06e91cde341873706c9023e0e381cf011e3222111c04f044504ce08581331b591df6353849b0ef923fe694850c91fb0e4c47e465f8f46197a47ec58d19d123de070845891db23dc476881491ef377417882df126523b641582dd103d23366fa806c8cc7132c33148c38b6e0c2a1e8c0291985047e1e8811e915f16dc6784081810201fc0eb489b8026005405d48938942366a442c0d701f103ee00f80fa825f039c26686ab092e04ba40bc4970992205a441c1e50edd21fe44380e711a9) (q (ReplayFast.packedGroup 6 0x171e35786d48b3f054c039459183d6360a2c0c68b1b11076e3e981db0f8d15fe163868b038233320edc2ef0f9502ce0ed80b2864f0ca419386890d81078e0f1849709d915f60ef84cb10a9139e0ec836309961cd42738779025213a2181c30306ed15be30c86210d450f5e58783d68a6b14d428a82390ab5158e34c868b0c5d14ee22f8c608a7311a422e8c668987130c26684c9137914de1bf89648a5b10a40d4452b8be60cb2274c6ab09d113c632f877289df118463044df88ba2e7a26dc22f0599135e0f481a9038e0562262c2b505620e1c13944ad8be618ca253c5f306510e8e31a897e868f0e9c1d1834687031b743a086c686f70e041bd448197b6091c59b44538d760ef2228c7db04661bf2221c6910d0e18ca21dc3910269088e29e8222876b1f243eb82ef0f990b6e0f68349022a0b6c19543a5815a0ad2101c63b04050d962c9868282c72dec0608b4e81670dfc0b1863b074a1aa42c880b309be13340bf86ff095a1be42be87310ea21dfc2e383651aae10ec29c83b4883b32843e180dd1929103e1a583bc87870d2c2f9832b037e0f0a1f4c5bd08a50f7e1a68d8a87b307a46844381870222621bdc37b11310f363218458878f37ec21943b3871635021d0c20102a618521ccc1df097e136a101c4cb03be3472100c2010fc2080a1b0c8d911b6215c6d5888686370f341ef8e1704410c5e24d8109067a36ba17cc2df118d085e10b83c084f70be413d430f8a4603fa13dc96104f620aa17ec8d505f70bbc41142f985f2207c17788d285f30bb416ec2f10ff50b6e3448ccc855b125415642d58ffe21ca15ec6b70c6d03c60788b80855b216424d88ee85530704345867c854718dc35b85e0852b1a6434586368527249c5f1851117c10a462eb85d90a190a361c88804813f1aec04f42878ec6218a13ec97312f61244439427b85d6236a13cc1e91256056213bcb63059909c624a848911e909b65d48469174509ae14c891484b70e4c6b54231846208fc1248bca84632fc41198c12844317c4240421f8c0a303210ec21d177e08fc5f0421d849208cc60441bb8a0e06ea10cc1cf0599085e0e082cc84270f341ef811b09021144286420384022eec11f8bd68403092448241f197ae18145ec41dd84a609145f341cb8676252a0e1c1150f0504862fe8120837709943da404d804a01320d3c22f1a16016433e41918be6250a0bfc16306fe064209ac6bb0c8d047627f85070bc103fe2da85e081f716940648de081e303c4237846b17d503c65f7846d17c903b60e181d102ad03463228ce8819f0e4c29540cb89fa14142f040c58d261a7c34585411995027e1a585f30c6d01ee4918b8c80f3140c283830d0239018641c88de805b140c27f8560802336140d4400b80c20eac1d78011005a299415e809f140a131453880cb13ba08f400582a5151e0d74465400b80c2032c4ee823d008e027c2628a71140a002c558802d14ca159c15e801104ea27141d583a1075e0ea451c8083055e1464391802903420314102874f073a01ec03c87090a7614dc328871b192215fc12d821d0b3e0d8418b87bb112a24cc0ee87008197032c01682bd075e231a065c061046608fc07f409f805a0044005806101220ac404f823d047e03ec4ee409f805a29940058ab1057a0a1c38e874d00c21c2c54c802d14ca002c55882bd050e1c6c3c880110ace09d46ed8aad07ea00b4532800b15620af4143871f0dca384c048801104ea277436f8a5c805b004413a800b15620eac1d78dfb153a0f1c2b2809f140a032c0168a3905322a3c0678a7101da03c2016c09f140a00b406089dd02fe032c1d783ab1bf62a740058ab10aca004413a8061046202f4384859d19222ab438580d0805b05fc04f8a05075e0eac6fd8a9d002209d40058ab1026a2a3c14c802c826b05fc065809f140a00440058ab100c20eb41d78379056a033c53880f1119214b409a40f186f228140e181cb075e03c20bfc061047a08cc11f89dd01ff28e407dcd4d1559032e03083ad0752032c16a82d9042e260a065c3af075637ec54e800b1562027c5028e130aca0f1c008827501960b7c16d80bd14720a6454780cf14e203ec3ca86e501fe03b451240ff8056061404e40fb80162ac404f8a05002209d41d783ab1bf62a742b280bd14720a6454781c303960ea43948583156a19446a581a9111102f628c80bd0461032e04f8a05075e0eac6fd8a9d002209d40058ab1019600b651c8231005a026e04d87108197002c558809f140a004414c8a8f019e032c53840cf87560eb46f18959127a2a8455a83851449032e065801105322a3c1d783ab1bf62a740058ab10aca0f1c13a80cf01db352c55a85a70d1d033e54783af075637ec54e800b1562027c5028e130aca0f1c008827500c207cc0e181cb075a0ea451281a90056031c0c2841f0dba1b9c35f87970432160416e88a88197002c55885170a222ad4556895914e235341d783ab1bf62a740058ab1013e281470983c7002209d403081f313ba1b7c023841f0dba1d0435f840f019e031c2538aa11a3e289204fc06100220a6c51c8233052a2a3c13a800b15621464101870d19620ebc1d58dfb153a15944fa4011819603b404f82dd07560ebc008826d0a0e0eb4135801f061e29c40058ab11bae28141488271153a0f1c2b1806103e62ab429a8ddb0a22) (ReplayFast.packedGroup 6 0xe620eac4e3039b125424589708307138c0b0c96b091e259a0aac5010ac1003e2ff800f0c4e01b401483f902522adc28d86ff0ba21e9c3898247040d04a655b847308be1a14513406d800e1bcc51d400f8bfe001c0e9868d038a1a6c0fb862f021a003c53482e5025229042ed80e5024e055c0364129805235da05ac1f701e608dc2d740938de62a0a003c6750126100c0e281d303ce055400386950d1a138c0e6869b09c218cc4bf853b15d21114420886b10de21c443680b510ea12ac56c8aa710ce321c020838d06e5024e00381e70d1a1a6c0fb863103060f72003c093000e07dc0f381d503a607140e6816102ba251404b8d4b02510586003840303ed024e00381f70806024c53481e703a607140ae8ad9016a352c22240b589c61384435886f087e21b2049c1e703a60714243815d012604ac04bc4e310d621c4244886c8127352c53489e303ce074c0e2848702ba001c0fb812913a201b6230886a800f079c066804b000e10845414007838a074c0f385510ca6055426180cd009629a4003800f0486154404b81250126009c03686d11922097c18986d70dde0854066804b09c2032432d80e9016a05f428884d50cda1a5c53f40b581920f24092800f0486024c01381f3021a0334025868d038a138403686d10dae1b6c64886bf0dde1cbc3c7825f08f202d407483470ab60c5419b817d02c2182c26a87bd0ce20efc43b44c3819a012c21089de83cf079c25f852519e6277c50381f709860304415472d8536083234fc067104514be2d2852e8a4b19d44e98d27019a012c0e281cd0352149427084d50b1a083a2c9c0cd084e012a25fc0cd0852012a15dc0cd085a012a0f3c5210422004c00b810319e619d4066804b0d3e075439682cd0e661cd40f38671115e0aea0f3c7350806074c0e2869b02ae079c25f83548afb164c2be41e78662074c0e2815703ce0e441ac47358c4e18b439a8747872209ea39ac33109c6138422a81e786f2033402584e10f5213544b5839303ce256a399c68d038a0f040ea869f0e5a0b34476472d838a0754290821100261a7c3468d5b0cfa0bd41e0827a8e1f138c27089d913f6278a369c5b7130d08de3698029008e08dc03645db819a012c04b800513ee10bc51d42bb819a012c0e981c50576055c066804b03a61a6c33886270bb60d542828d5c8e03004c6cb46f3819a1084025439589c60e541eb827184e223e234bc5290d36074c19685b71b920c2a1eec3dd12fd106e3a0875708350a061408950888b07540e981c5039a111233acceb0ca5156608686968987167455944bf990e0cba234ca9f0af2299a22ec6f30f2d11164a289e5024a28b2094c4e30a76189c0948a2102562742094c1270252276a1cac4e307ae23ba178c8b1115a123c45942e5842a156412189d4819b0bc417283f905ca033422e8465000a0fdc2128a0e85cb033422e8465072a0b940e9869b144e2a9c22280fd150605244ef840303ee03cc1218215065a1d1c5398313119d03361ca8a6915460e5453480cd07f210940028a0c819b03341cac68d0d2a12e423483950ce911a617284690e5a22d2234c4e1098611a425d84c1117511a627084c31172131c45b439585e21c041ca8a17097e11bc234470188c612fe2118ab6872b108c55142f185ca13844b58969097e2272172c4e10e660b94263871c85cb1c0417282f112fa0e544af42f190520bc44bd42e58e66138425d88270e1e0b9425d870109c225e41ca895c8e671cb438787010e66256c1ca896e8e670b94411472d92d61384391c4bd12d111a639184688e5300bc492462583a607143128d1908120552391c28507fa289a234c46914591c7e03780208e3b13044ba470f8e3e1c04387839712211c3e387871d09821c7c4be471d8e3a1c7e387870109c2131c25d8979072e243a387c4e112d21c3c4b78701072e2432387c4bd12d51c06380870f0e3e131c25d84e112f11c7e380870f0e3e12f44b7471f89c225a2387c7010e3e1c3c38e84c112d51c7e25c81c5039a06b450b81af084a2a8a38ec4e112e91c3e27184e1136e26f421f89aa8e0720d426388488e0312e40e281cd035e1a54346842b0cf1024e023804901251bfe2d285a71546321c53946fd869a17cc0c886370a8a357c116815b190a1f0237cc01500360224039814d106d1b7e0188d90855b1b7c15688ef092e218236fc85d11f2126447545858c72055a28fc51f0bc1017e02f85848517157c2ae850c83571b040d5409b85160304014809b117d1b6634c868b0c611b5636c82108a9700fc6e841fb8a8a07ec28f861f192e16c42bb850c8a8f14a46e48ca0876b151c2a54279876a09e2148c3b505211b3e1da8d9883770ed40dd43d3876a0f4a0b9c3b502e500461da80108d9b0ed449446c1876a3612320c3b50c8117be1da85ee8d530ed449545e9876a17a2350c3b5123d023e1da808e89bb0ed426e468f876a1e02339c3b51a05198e1da86cc8cbf0ed46634655876a1eb2323c3b50f6919161da8cde81a70ed40694119876a046231cc3b5191100861da80208a1b0ed4286453b886225fa170c2c105620b8207cc38b01f10e9e0ef83a6825b125c096451588d214ea1bdc3b106f5031635080c4860705c4181440f8d76103a126c515049917f62f68940816f0ed40ed80b6874f1aac331412d83b204b2087c3a7021d))))) (q (q (q (ReplayFast.packedGroup 6 0xafe02782bf0a550a1e34886870c5d093614382ef0aa61fa4409824d101d16862c3844500e61b3434c875c82ab14140aa4593888a161c36688ec8b1f00d42c788ec83bb07743a941d983b20b64177881883b3213c16b894882670764099446f98f211bc638458f9a4a350a2c3c0171a350a1e143892c8af3301c11f8c6a875b06fc0d442bb875a0aea1e6c63f079900460ed801083a707a40e945759b721b3a0ddc4ff037515be39d8dda8ad7076c32342f38e760bca2b4c29b0b0d120e356848286370c6c49f42978d5a168207dc46701f506d639d81b4817b0a5c05e456183d224ba222c015193909b62b0844504d915866348c6f08de2e8208cc32b0df604622adc2b106ce0ad22accb3904aa313a2a6c6fb0bd1150606e804e8a6f107c6be8cb282eb007c0ba856a8a6b045c6cd869d03ad0d4e2b183528a4b14dc4a9451b848e2fb21d3c37f074d13ae2718b17047a2eea271c233048e091459044e1965a091c5ea44c3849230d225fc6930cf112f6597888a88af115c3d444b586160e7a255c4c9098e223a0ebc1d70bf214321a0c97f068a0d0443444a98756013a0e5c4fd12c5017e02f897f0682072a249c43f1ac9123e4bf87fb07c30b9446f423780623274275823684270f8410986b2891b04a466544858d5a184a241c6af0d4e270223ec6990d1618ca23cc5ef0c5d08de0188743046d092e35d824a84af095c4bf43d7803e02ea025c3d7009508a602e8228836706cc6324473875e0b2433e8059019911a602c822e87bb006c1ee43f38f0e083c00983f2819b033411743dd80260f7222fc703097612f441e445b85221b62111c3af04463342226c3d30899036e06d8d10888b11b42358c74887f17ec2fb850c86d7076c1d7826906d618e4027443598221cf463e443182e612d2217c61b0c4601b21e7c1db057e09a41e740e381c602da12bc87312e6095c4bd440d810a02ea1fac3f5081a314c3048c4a881b181c3068c4c881307a40d441458276051402743fd87760ef40e08d7287eb30ac6148605184d0fce27e822e87b30f642c743e78d6e19da1eec01d0d990f6e34886870c610f662f78096879f18e40fb43bf8d72085a10ac14d027a013a0a7c085042904fe09f814f009d0ed6360804e8733035401040ff8a4e03fa1cac8230fd6039c3f7434788b61baa045c17b009d021e045808702550cde086830a862f15d41e743158f86354c4fd417182ea05c401043138bfe262c24a84c718fd0b9646c88d51106233a171c3ad022a013a15dc34d0be6128c35b82bd0c6615742af8291012e165437e428586ce1f0a007c4cd001d017602e8059009d0a06235885284f3144c64642718282064c027424f890624fc6b7424d89361abc3ad86f7062d0226044804e849717cc3a242438aa60d1430742418c760dfc3e2423983d605b41c481a880bf233c4bf833711a50016002805e846f001436f41fb800a07ea111c0050769085600286f8840f00142b741f7800a0f620f9c00504f105de002817680fb001403e41e7800a124a0ebc0050909075600284a883a700143544081800a02020e2c0050b71060e00285b082bb00144c74141800a180a095c005028104a60028540821b00142dd40f3800a342206dc00501b5034e002865e819b00142a640b5800a1b2204ec00519b5025e002864481270014069406d800a1a8a027c00503ad012e13888ee801f1a9c42f400d801a003c475849111d1003e24b848c801b216442d848910b9001e02a8d5a800b1bcc003840d000a04a42438ab70dfe1a34271869b001e07dc31785130c0a17443d086c310660e541778558800b033402586f3000a10a45034005801a0014007c407000d0036379800f154e11cc2718a691546001c02783f5001a2a6a027c6f3154e001c0fb80f3009e37041ca82391475013e37981f7021a03cc00385ff0e52370451d400f8de601b400780050056013a036c07700ea11a2027ca690de62a8c064800707e62a6c00780f3009e0f6c54181f7048207cc10a83c90d7e1b2c3848719049a088c51d83130d2e29ca007c409000d00362388966800f130c003806d0496003401480cd009613843798ab70a36081c38886e50852109c20a8a0715662a7c14b81d500ee11f404e400d801a1bcc55380cd009610a400786f301ca100c0028a06801f03340258421001a01b40038331154e289c312812501690036243800702560cc40e981c502ba025a003c007001a003c51d83fd03ee0f9c51e84bf13ee275415d804d148d00362618029001e024c00681e703ee0a14086824f0296060c68c41e78c5a0ff421a8a26801b12fc00780930986164c066804b001a1084503400d819a012c2b4802909c632d414b87110de21b940f3817d0002027400680e90246019c25285ff0c5a07dc0868d7683cf03340258421019a012c270843703ab32d43868cb10a320a046aa8a670aca15e454f41838bfe35da007c00f0de62a9a007c093001e060c4f881d5000e27542ff862703ee03cc29a81e70f1d060e00389d503a6138c0e2818313a2055c236802f0862197411b85a70b4a1c3a11bc00713aa146c4c685d10f4e1c4c17182068307001c4ea851b142e278c2d2845f030617443d381e78e26277c00389d5019a012c217842d139e32d44f74183942e278c22f8182801f024c00781d592fe07540c1416582ca) (ReplayFast.packedGroup 6 0x15ec4bf83430906058c1d688511146229444e81e309360a5a0b1c16311b10db63f7843f10510d0e1a1836c888b02dc163442f84f610bc35d85ad01f910be53684270b1a09ec22285dd12fe113c4b588d9085e1062227c163083210bc1b8416391aa1fec46f8839098e058a222c59101f910fe0ef84ec875b156457d8255075910be217843f05de26e426089c0887f21342608844885f117c26384bb05de26fa20cc41904aa092458e44198a362d1216bc2ef05ae251a1ebc7c102820f5c08044119242030401042dd85ba234a050c0a1014e07a4347858481c70b1c0e481cf01c50ff616488ec86f702dc33e433f86f6149444c419d92fe0a5c19f4197833a065c027412182420cf464f421f843e30221f4cd9f0bc616fc31e43dd8c860fa21d6cbb3068b06145bc4335866a0d121b8c72312dd0db64b5889d099616344b743358a720cd429c8c6e86d312ec3904361897a23aa0bcc64d11ee05e21a2cc690a2a31d21a1c3430992131c2c688a68687228c266858d12f905e61b8836f0b7a05e214bc553052d0c2e2f1830b0222055a19ec33d11ed0b7e49a896d05be208a19fc97b114a1f544c089570fa215f219ec64d0f8506de0db886b0d3e235206ec0dd06150ce62a9896c866b118c62f43338b1a162c2c485e8865f22944c0837f12ad0cb627e85030a0a27ac249431598f21d845d2406180c225fa010cb550fc62dda002c005009e02140104089810a0222057c017015d02a645e897f06762422051c0a9014618e2173c01d017603620d6c52d03590b5635584f109d10006372800085a32d040608b70857b129c0e241cd9066073441f848b10950a4e46c88df110e1cdc46840ab8156010a13cc03b19c507160e28334839b1254244884282c325fc0e68160849b25fc24a849910e105ee00e817a848b07046974237931208220b0c16112fd067e270819f04a21382104c4eb09c61d9a094c1290a1907c621f832c83ab1c5413c41a78a8a069a0bdc01b02f601720e8c5d509e6173a0e2c1c510d20ccc43241c5867e0ce44a540799ab6007403c41b596c61e0c49f419f848a2c6a0b9cb5b030a2df2097c12f08d6137a097c4ef1745042e4858c5081a313f468b40b58c5e07141454083838e0eb2039c173096d00c6203803080af18d42f88597057a03fa018c40505d202d4018807301a2020c35d85ad0e020fec06880b5006201cc02b8053127e161c0858dc108a9042e05a803100e6020c17480d10d7616b402b842b025e014c49f8063033e1854085419f801a182413e408381a2020c14a80b50062164a041c2e9016a00c403980ad0e0202d420c842b08520ba405683fb01a204bc04185690b1d020e0f780b5006201cc02b8053127e01442c384450122020c02783510be60cbc18a819f055e0db4650817b050e10420cfc36905a217f41ce4199833e0664027412f816a00c469140d187f6034208fc97f023e25fc467833d10ad034605a803100e609ec0688355025e014402a81b507fa16e2097c3a9088a02d411b88051b4903461f782e9016a00c42c38073025e07440568701080a10a421585e503aa034422b82fc81a317740688ca083ab02d401885a10b71074605a803100e6014402a82e9036b0a7c16385b882670c342cc81d4825f0d6409740d981b21502097c0b5006201cc02a80530a560cb205ac54907f602d2096c8d10686236208fc345098502d62038405023e04b467e829504f6027c35d8ccd016a070416685b8825b047c202840707de018c13d8603025a177406782e8825b09ec09785e50a760774174828d02170bf446b88d910ae221c085812c825f09ec099828d12fe04bc3ef87af05de236442b8d13119d04be4bf81f1025d04ce39d881b049a20b208fc133080a101c08f80351b8201cc2b183dd0b71047e08f813304f61aec20284070662018c17485ad089e04be1b082fc823f181c09985ff06621014203844503b60fbc39d85e50be2165c49f8351023e06fc0e886bb004600d41e0862f06f216d423b829305d216b41588387072610bc13985e1056e13f468b812f0c2a06d43d982090aae31aa0dac3b105aa06d45c0412f825e0b9a304c5f90462167433f412f85fa04bc17788d9092e215a097c82f0fde20a409787ea85cf087417345578aae31b2303c27d09220bbc006449190521fac24888248ba30ac42e882b482670d640998dc10bba181c26782e8889f17e422746078b1a0ba2267c393056904ce20283ef06aa1794203858700c604ca22acd4f0a02344412bc7a905f904ce29d833105fa1ea421e845504ae09b421384cf09a221ec2fc8132836f21ac4b5894d036e25b2254c8c30b6e037606e80d909520c2217dc2fb12d9022e1d483b7070e022a301c9151a4a16e401a8d4305320ff22fcc39505de0b522fbc6270bed11be2378ba48bef05546c645e988f2176e2f085af8b32060a19bc3a9066e0c1c18585af05d1113e5d7824917010e9e1c885908443113c1104317862e15c40ae413391be215c4bf88d7110e1a9c41c81328687237c1d3888685fb0bf44b643418682215c469834312fd1746130839c8b771aec2d645b985b216c646d82f985f21fea16cc2d905ae0bbc49b42d990560b6440a45af837a16622adc55b061910be2bb8573085d130e19d886483af35440eb424d849a07720f8c1dd098607c2295c6990b25)) (q (ReplayFast.packedGroup 6 0x146122808500a10dbe0b683e906dd017607b80f5094605b41d581e903223214171805d016e10340038cfd0c790dde2548376875b0e2c6d0439998ca31ec2338ba685470a8c5d3417382e62ef207cc0d501f2367a1cbc6bb069612b205ec2df0a8a082204cc73b048e0f42004c009184202f42ce8098817b307405e8423184502f660e8413183e15941cb8bd10012308412480bd084a2d9a004c39916ce101c0048b288733109460e400980120266611842318390026060839717a2091c39d80290a3222fc38886e5013200241e8439799e630721c4c05d13110236046843286f7079c0f484a4862b076c18a4369811e0ad205dc39706d202b42b68d4b017504a63348665030604a21b4c58d015a16a20e9cb47047a302a09bc13703a50d0628084fd0b990cb61e4852e862b19041f342bd857a0d02187c47d0a7d0c0e34584be85e30e4c1df418f8b92063c35a42e58052233205dc4d30361014602880ba85af0e4415a42d18aee09ba155c59d16950a8e0c28b7484bf097c60542a19a7e147c30f85ae84ff1a2c3498676849f0a8c31a4223862a095449041f398e2167463941dd83ba31e428b8c7683bb14442898c7a83af00ec108415f82be2c641198b228393305403a8b74837f03b46f9419d869e0b4a0b2c2230599058e0a9803082c303f4021412d85d2023e2c6808f080e09ec0ed808f0a3a058c2c485ef084e0fb41fc816103b204b415582a7072211d435d879b0c6606fc187824f01fa059400682d104fd059607e819f025f04bc17e4163811e14740ec812d05420a9c17282d706d223b20b0c403011f16340ec8161025a058c01884a3052a11d4038806f05560a8420b83fd03b6023c31a829519fa11d40b280cb045905960f9837b073a0c0c0e4416182ca058c1f7840507f604b4018807100de076415582a103b616242c58417084e023c0b081f311d9058601882a10556076c04786bd073a0eac0eb816082cb058c1f7840507f604b4018807100de076415582a1054e0de42bd8391070e07b466686891126067401881ed199a1a2c34386a503b6080420b8427011e10c40ac80e5065a137406b85dd066a208c0ee82ef05e226840b289a6865b357c1968dba86d315ec096839103b20de406783870339058e096874702c5078e0f188d882c7163413d81d9025a0a9c298816283930eac165822f039207040e7850506ee178c0ac42918c4e34fa0f0c2910bde05da061c1e1018504b62118369025a036c1b8cdb304f50db6124825516050da60ec845304f50d5e1ab83690e3a25f2110c3891af5046e08d82208377076c0dd42c38ae60b0a1b0c1ff0731084e280821284e300e4138427f90021fb4401827f0fcd0d5e1b8896a85530ef415483ba825b04b4174429d8d8206ba096c4230062036c2c5858d0af609ec1de83bb0d160704096829d0cfa16e2096c80505ae04b20e8ca6f03a10b0e1618846868702dc339867c866736a411286990a990c6e0378010862701c438f42e59a6a05542b542df806214c216bc5311a6a082206cc0d9060d0ab621680da846b0b046ad41d98846036a0e6c017035708d4282835681b706ac13d869901b607640188153069e224c34585ad084e05820d5c0db080a036c2c582ad03b210ac213858903b6163416b814d00de01c40d5827b08ea0b7c0e6853502c10b7e23a80db03b601bc038814d035607641e08689112605861a1816118d10b5e01880da855b1c1406d420384c611120ecc3ef01b501f603e81a8839b0ee435e41cb847a2c2a09ac2c70b020b2206dc42b026a100c13d80db08ea04d43158627084e09ec2d680fd04da0bf206dc13504f6163428e8c63195a14fc0aa85430396109c0e6829d0592338c00b889b01b6179468881d881b7072c1d4835503da1db406d81d9866a0bf20e6c1cb03b20d242f2853b08a207320ecc1cb06aa1db40e6816108a1073602582d1100e20244018313100106de3f882ef1155058e1c383790af6067209ac27b026a0e4c1c88387054e0de4213857b02c6067644388d911be080c468412d855a04b20b1c343083104d6215827b02c634f434581ed069206740db81cd090e04d20e6c40b16c6109c2b08c83035e29b4166816b1c1d04d613d81630b1a34f43528349026a15ec19881cd03b20bbc4bd81e512fe13b414b8981129e1dbc4b641d987c225fa0e6c7fb1052208c4bf882f098e139414b882a836f109c6bd419d84f6058c69e868b069206740db848708162d8c41488d90fba0a7416482d6836f34f435281350af60cc40db88d905de25ea0cec27b02c634f434581ed069204d4198819d090e102c5b181cd03b20b7c3ee8a6d1b6a058216fc2e512fd07662c682df0fba0a7416481d885bf240424a88f0839b121c3fd87dd14da36d40e6419d9a7a1a9409a858d0af606dc0f284ed06360ccc0f2812d04ea25fc0ce894f037a1dbc16f433383ca13b44bf829702590c6e0f284ed0b1a15ec4bf812d052e26020dbc36112fd058e13d81630d760f040e081bf0b5a103c217858d03b60ea42bd83310686109c18d84870c52127c0db812d08de0eb412a885111462294383889e8637109c2c4858b081611e41998b6306360b1c14e8419001a31a20c5c18703162e62096c12d0b710d863fd882b052e0db2096c1bd0259058e217842711c21634198816283c712ac1b041638bba) (q (ReplayFast.packedGroup 6 0x16446a413d801631140018c15008e058c1068b75054604f20b1c06906b204a60de85b880d3000c005806918f61d246b480fb83ae0aca034c1230006002c326835b008e2e9c622800118ee1714289805900d2306c011833d18ca032410d85a501de31cc37887a5086e174a076c311063a097a062c12312fe03ec1a681b28047000463b802304220d04605823f11a901a6091830112721c9c013879f168e37c40a98c6c80b305e41cc40478962000c00580590565000e001872d000231dc5a38b7504aa03043fd40038e5a2dd40058c45000231dc6e0816318f6077463686050e0a00c45d382a3024611b44bf802b01f6000c1a681b31835002e023826b168e35145ba80c10e76002a023cd4516ea000463b8c15008e2d1c6e08c7b0e0a00c45d383ef0246054c0158c5718da18140348c0b047e0ae40ea870a80d3353c27e8dc118f603b468b8c1b06221ec2023c0011a8a2dd40608c7704aa1fea005c299101900066a68ce319e609e40818013002e008c13a8129033a2d1c5ba800105ea30540e480c1012a1b74648800b183606ac605804703120644636400b99e6002c63d827916ea040c13a8d4d168e00040608ce3004604a417a81c9012a1b8c37786dd0e4e067400980c705fe01a4074831118da048c3168354801733cc0008291001606b2000ccf304f22dd46a68b47025233ac00081b101821fba000ccf300160314679827916ea35345a3819d0252040c13a8ce3002631ec06081a31816262439f831118360bfc000872a83a731941cc83c901921c5a0dfc2ef1149068e060823d0ff506766798ceb174d031629081f90c4e0312094cceb025233cc5d341298806338c0118013020609e46798ceb1a9a06740d181290546311417a8b4700d309d409387b1062226240344129837e074a062cd3f018a00b409441d384f233cc5ba8185188906fe6798c7b19d635340df8291035b19ac333848c834709e46798ceb054633cc6228cf3183606746a68cf3168e338c009801703560bd40818275004609e46798d4d00d32dd40608c1500ea011e0938c151816074c02382b900d21b4438d8c9104ba13d453e419d99e631b20c8c3f118ad0626024853d047a29f20bac59d018214da0b4c1690312061c5b64169868a313a0acc02b004e2bfa09ec283112104ae283812a8147142c051407980f2342a045c391011500160fe8004826f0ebc15f412b8a16084a090c1db0685028e28280a2823b134405683a68227076c0f4829c81e700fc64540ed8682353a069cba907f203cc069842516b1034e5da80ed0b3a144406080250e7614dc069409980920262079c3fb162503b62118bb681a7104c5d540a38bea1132050c693096615c204bcc391866118c617408180b2083202dc05b0815016630080850072025c6758cd70e0a052c09c814319e613f413880810142195402c832101ae33ec44040a1812e02040428143027209c466b84fd19e6052c3828ceb05360a940908cd1081502060428097028604e41388cd709fa052c6758d4b05360a942348081026a0d4c1644081812e04e401c81db010a050c04085ab0d1e0f5a04bc2a506e1021e6bf8303012d02161d783a911d901fe251805e80bb0d2c13d4003800634ec6e34053869e09ea028c1e903b610240b4831319ed001e251815b03d2056408980710222014414a8475000e1374476400780a2128c31a800703d20564029847500ba01fa029c1e902b2071c0d640518946014c028407f8b4619c41cd405187f2128c203805102b60d3c330864b01da07a40ed80a30b4613440f387a91189014625184071ac5001e0f484a3000e014403f840702ad01fe003807f094602140ce815a810b101c02840538c4e101c0ad405183d2001c251805102b2014c03fc1e903b60e2c1d98d2b014e18e2029c1e90946001c1ef80510c6a33f40ac81cf00fe056c029829500ba08e426b838f023a032c042836b059d021600a84db04dd01fe0b6837680a30d3c169800700a204f41d681f680a301fc02884a3000e192c0898d6303d20f7c0b683ab0fba0b2c11483cf07aa1eda03fc4a3000e01fc32581111ac60d3c0f483df02da0fcc107820d1ad2140420482870ac60e3c25a82cd0f7101fe325811303d2076c05083b280a3014446d405d83b6028a028c34f05b9001e07a80f7000e0d3c09c81f7016e0b3c02884a3000e05b41c5805d06320dcc3248287130e06041d2407d996601dc52f405d869a051c0f4830b0a02335c056807e80a3001c09c81f700a203dc07a80b70756338c02e838b00fa068c03fc1d9056901f61d58007027207dc07b80f5016e014402e81e91a0d017604282c305a20272028c007069a03dc07a813903ee02dc1a7836f07160b3a003c0f701ea128c0b683ab03d2076c028805d003603cc0958137010e01fc03e81911a6e17cc1828007049e18d42938523086501f61d5816d01e604ac02881e9094603d407b805d00fe320c1c5822103b6021c00d813700fa17ac069840102ea0a8422141758756076c0ba839f0a0a141c28085b708fa0f6421940f380fa128c642836f07160ba2069c63519fa33e40ba407d83d20eac0b684a301ea03dc133805d83b6034c35040518946069402e836f00a2068c0d280f701ea05b41d581e903b602dc134807d0d4101460d2836f01ee07a40ed805101e618e4133c26705d1) (ReplayFast.packedGroup 6 0x1c0400e801b08d20c7c0ed8031076e022c07783d30b8612bc2fc82fd01e2091c5864079855e120412c832f05de20743f788290e6e20ba03bc47500eb09f4177849080cb0044096847500621aec66c8ccd077a14c410480bd03b607042af874b070e01940cf80cb0c2e01dc03a82b10cfa109433985b5085203f4097407780f201da065c6bb03b60e5c319830f1a16069c13285ee80cb11d40188011080614c2008c2d900221aec08185ad19d633cc23a8065006217e40b940658022040c0de84750062338c0098ceb19e626241a583c30f86151c17d892104a201ea008ccf308ea00c435d80030022019412583f316c616b4205849f01fa05e427e8501045e007406541798d76000c12583f30b5a11d407e8cf3006208440098017045e1414065cd1104460bf2032ccf308ea00c42948d69042206f40098547078608bc3db8629019e032a008c6bb0456092c1e1840f0a520194008417383962e1a046c08d160608cc582400b8bf20db400540c585920a6410b40438086031407e416583da04542234101807a261c05d810081a335346a780d10005058e43f885682bb0ad4158838b034a0f1a014c0290ec9033620d86dd1bd1024e049855a815f327c1428ca4811b091c11e8b7c80cb0ba4032838d0ce2107433780cd0a5202bc04682b0819b16dc1c6830d003e19c420e83090cde177c0b180af0865031606680c5008501961fb866b0b6e059418486670a4e01940ae85de80cb0fe42db81650612149c33580bb03fe19cc03285df013e0aec0f740af815e05961c682e8815f02ec2db830d015e0e4c13d41638cd60c5a0a7c1db0ce50536335866700d904661b0811882930f8c0b240bb8e76339c05d8738828b1ac40c6881681330fe41f68b69165603045e98c37185a146404c414192b625541be896e827f07a40ed8d2b0b0904f60ed80b704c618e4027413385562d32087c0fd007502160428214810f0214043410d810a0dea077c0850711036604280d881db02140cb4005810a0012075c08502f503860428198816b021405a40cd810a0512062c085027d02fe04280cc81630214103409d810a060a04ac0850281024e042810c8113021404e4077810a024a036c08500d9013e042804e80eb021416081fa80d3132c0ef8683199e05fa032c0850266007c1734059810a02241394037802a00da023c08503d20ed201bc01f0405004604285da8017202c5884003808e00c40058153002215e4001870500b200dc63c846d05f901665d28cf30cfd00de0238dc1043a00461fd8046801708046798003001608ec61a400b9812000e129823f000601641004003808e0fec10e823f000633cc5b0806519e6011c6e081dd0e0a0fbc11f800b006235140088c0b1806087c5c38c0d180214cc236865903a21552008c55304f611d44bf400b808e00c41d0800b02a633cc2bc400b808e08fc1298bf907fe2fda001c00b012208fc1248011000605cc6798c01030a2e1a008c00b047e094c0238031028e05241008db317f2352c5ff86350c0a2372001c037025a002c048823f04a6011c01880691b662ff42ce806f000607a40084069810a011c1298249047e0244005812d006e01a40188153122a0acc0a78051037e1fcc1768553036e11d43fa40698e7600c45dd82b5029a01a201bc047006a00dc10e406986362242032c9ed008d002e0968091047e0924129804707de00c4091800b177608c41d08bc10e0a1674288853316fa01945e6846d0c0a15543c6878b0ed21e6424e8df117862ee42e080e10ab60ba2032c047001600c40918231074208fc12483ef1782094c5dd870516fa0874293802b0b3a1cec03485ff19da18440328bc7178613e40c3846b019215bc22e80ea80d314cc28885550f1a1e243b48cb10b06194407f8bc308c21272032c527005633b43088bc71786061c23580c908e20d1c075400b847e094c005805999e62fda005c0471b8208fc1f7803104d6054c6a78cf30a1e2fcc0fa800b181a301c601859d0ace087c1e285330aaa1e1438d84fb065a0e0c2d38c0506b61f0c5fa40478fba011c12a823d19e63022023c7dd008e08fc6798b22808f1f746798b44808b0d04108403b972a00ec1fc8b9880772e5401d842516a500ee0228b0900762e6c288873b172a00942098175172d01161fd8b948077108c5ca402380ee1b12001c8ab05d61fca000c00b0006008c000863d0d0e20ec13d4001800630540058c45007608345ba8283000100ee0118275000202b45ba4001800630540058c450662000402380230076306c3e1854700b20d7c63d8c650b4a2e9c064839902fa07d463b8075005614240e986eb0dda1bc40228c910eae1b843d28449012a1fe40588c6d00d22d1c03280bf01da043c4674069806a167a02cc39912a900ee0018c15001600ec6224023800630540058c4500b2008c60d803b86ba234440e82ef12ad008e02c803b0246011c5d3800118ee1f0c63280c90a8e31ec0ee83990046031407786050dd631b46488153168e03b46e6403b80622d1c02c800b188a000c60a8047000231dc03482a300760954468837f06ba237c60d86d51b7e09fc16485b080d30954443405980d200c40348047001631140b182a310a2011c0058c4502c60a8c001813d174e2d1c0938c6d0c52016444e4163808e2d1c001800b000231dc01d8dbf04aa)))) (q (q (ReplayFast.packedGroup 6 0xcc40ad803b024a312c212803b0842313c0b481b10501014e0408b6d0aca107c03786e718921e5c06b879318a500fe01f8053020201f62128c4280a70cc46a5810307ee310a01fc4231885003e31d800e802304b42e8803f002234b201fc12d0ba2004423d400780a6128c00383fb02b5001e03e803f000e025203ec4a307f6091203cc017023101ce1ce833f007501be2b28381083d018e12c829280bf005c1b0405b89aa1054039405992ae059c4bb4051825a157c174805100ab03ec157405184b20ba40968051062a16e42dd81bd00160a4a028c5f708a5011607e8044809f15fc164402f805e2dfa025c0c900f1011e39d83648007152c00180f2808b01840b180d28073194403140078006001a01ac5ed0b8500b6009801b044a1532000c2e900020a9414d80311a9e01bc6d98d3d09fa0d24345822f0071000620282e9005a00c4068806f1a9e13f4117804504b600040fc80350566096414980df037a1034042403587de0ba40168031011603440378d4f09fa08bc0228705066225fc280803504d60e1c1dc85b90612031415b80e30d3210f444988d90096171c21a404583da36cc66682990d1600e616485b8805b0ba40188d4f03da0d2416d81650a020eec06a8d3880430f5401c83ca8033011400981cc80132c440608b56800b0e4400c80011b8203ac0164001851a006467983490662001400181e9072234ac21d827502fa048c4708da109a202b420a84d31a82014406c815309420434201848f12fe0024000802106722dca000c1dd008e00045858ba5173a00942a9807c808f056406380e90dda1b846f48c5b188231641c28c5c80132d9460b8009171600041c28c1880330e4400c402d800607a40ab813f014e020a002c003000a0ab4146400587222382001c2e9011e0ba4002800300590016002800305d2023c01ec2af03420ac2002c00305d203d407b81e911da04f40c9819506d1000e00282e901ea03dc0f48ceb042202045368d4b09fa13fc02d828d007a016409d81150386045c31a80030096017c026403d85d203dc108850109fe29b40408cf3000a03d401e8047032a05ac05e82b304e615d40508432808f02040f481af01ea03dc02d82e9051a00f414c844511d900f6174805b051a02ec07b82110a0213fc27e8d4b14da0204679800501ea07a40ed81c30caa013c023819502d602f402a82b30d4209cc01e809300fe025a049c4410282309202dc05b0126231202dc1e901ee03d41748005010229b410884ff027201640a3814b0722016c089409383d203dc07a82e9000a0204536821109fe04e402c814b0a02352c6798335017a1164085811d016e23b202cc1a501da0acc05b805880b733ac679805b003604e407b821109fe29b40408cf3021603b40b78d74800b0ba407a80f703d205b41c580930296051c09c809919e633ac0408a6d000a0aca04cc16d01260ba41c581e9013206bc15682b4813302b4174409381260ba414688ec81270ba41c5816d01ea03dc0f480b706ea1dec171864901b90016002840a80eb262c26384d90d020b52021c6b7021d00f60098332807317d409540338a02028a016c0ad05ad00660568368802f09ec01e803905d2005c04780db06920b5c07e401785d2023c00c82e9007200f406d8033007e005c28285fb0ab60ca41958545044e153c0e381cf02ba010c205401985d200e401e82b104b20ad401980190a6200b41b3827b051a033c149402d84f6036c174828d05b603f200cc2e9007200f41588259056a036c0198017002a004c20180af005a04841308019012609ec14680cf05b60a4c03a819e8127004c1748039007a0ac411a8261056a036c00b89eb0646024c0aa86b70d7617440ca819b026d006620182e9007200f4158826101b600cc00c8017013204bc65089eb0a0207c41878218825f2c0419382bc82431314476402d8562141c132855b045a129c01640db802600e4019803d04f6036c09682e90562096415a8387019e0484146829281b700fc17480db04f60ba401e803905ae04bc1a780fc825f04bc01e8033007e004c1aa814b02861edc3ee4143807a0ba413d8039099e0ad41c382b104b20b5c149412f84f60ba401c803d0562096415a8387099e0b5c149803d00262624019803f02bd048611b8530821f17640f0410b8272050c027410387ea0e8a080c2b505d103c6144810a81df149c30840d781ae16d408040eb817626d2073c7ef105e20744c5824081bf01bc038817080c717744c580d2809b013465b8b2c809b013461e83f91861013602683e51861013606f8c3f0aa2018c61d840b009a2daa06fc57b1862108c61f40cd829e19f2017c02f0ea9032e3ff810e817b037c43c40278056009c57e408d81d608ba045c475006101e60158187019901de03c8b51171a01dc1fc8413171e2e4c39d8b9107f61444583802502e901e62128b8c80ef108c5c6406581ce13240a2401d892a063a008c61b029a175c2ec8672801701940088475003a18b400585bb05d1002e0188d9500150076008847500621aec00e82e90b5a03f4005401d85d211d435d85ad01fa007423a803100221aec2d685f9011900762af81db00ca0d2c4c48d0b0026007403b828b04ca048203bc0650d760d2c4c4801d066e342c0de84750b5a15740da86270c3a157c008812d0062332403b80791312) (ReplayFast.packedGroup 6 0x1dcc3d188df001600240de88d0802b179c18885ff01fa047c1aa848500ee154c0b1400f801e21d2009c00d092a077c00184c919ca1dd43d585e7062217fc001873b015222f4008c553090900262f3800d03be000c26c833b05f1000e13d873b12260034004898100221f443ea882b11b616e40de8957008e2294002839110e600c403380028023002413d873b1226001c4bf801110e60014094832e802320ac008800d0eb21ddc37487710ed61dd437a849b0e76244c1bc8009130209ec3e887d5105604a4197817d051a07ac1988831026206e4083810501ca030c048802b036206a425c816f00460162004c27b001a20ac39d8913019e001c12d80bb066225fc43988a50d5e126c3ac87750eee1bd4374800900261efc09881b9030a030a009c82b0023019c46d400981761cec489827b04b621cc1c98008801b25ec0068828801f03f42ff8039072a19441778044801b0bbc46c400b86fe003a004c123019500062dc82e900020964130829280030ba446d8001011e0ac4212842903c600f40f98407168500062dc82e9011e000402a850104f606f409a828f055100061748007115e16e400582f7001a0b1c05c805f04f606f43e1806105d20a9c1528cf30002004400488d88023202420888f0801316e417481bd00121a0c3b8873106c62342006c5b905d20044006806e8023006417482a7000e22bc00585b9064a089403c80110382004c479807100c2198c000839c8027001c4578044802300642dc800b000e22bc174867d0d1600441ce8ccd03da0112008c663060a082c066400b8b720ba400a801f011e002c1088501061a00360de827a801716e417480150036007c26e8037014a0b82004c391110d001e2dc827b0022001c00482e908ea0d2c00985f700a2008434985950016095c00b80f9006a012a005c00b05d216ec23a800d002e2212006c2e90012004c02885bb072617dc008800705fa1354136400b80421654009804b0022001c004834b05d206f46f185f7001611d42dd803302c603f40068ba080430ba400886bb00120d2c00985f70c3a022402883b7037a16ec2ae855f008202340dd806b0012004c1748011000e17dc23a85bb01fa095a009c00906961aec17481bd08ea16ec0458011000e102c5b181bb0026186c016802100da0274164821705e2193c14c829f023605842ba4021805a002400886bb0116001c205834b16c6004c30d82e90376002c46d81bd08ea16ec1d8812d056e1cec349804305fa058c07e887b004216d401389870a1e00a43ec82050e1a215c392849705e61f3c471888d11ce23ec58580c1016500b600882e90016236c23a85bb025a058c07e800d10f5004e31782870ac617c40a4401185d201fc004827b001618b4314824b08ea0cc444388cf10ae042417e881711b1001e004805d07f2002467982e9002600b40178007084207a4212812d00220ad2017c01306a20022016c01300120d440a8800680270fdc1f2812d05d206f4679800b05d216ec04584f70562133c031400984f6002402486bb199a07041f58295013e09da004c00900f600c4034804905d2013c01d86190c4202c40bb85950582014c0268013005a04b4017827b051a06f400583c311b6078c36987c301560b8402d8080805f352c017401385d2023c03d8049001201a401d86190c4205dc0588595009e02fc0098dbf05be38243c1804d00a60b0416282e905c20abc070842902c6078c5d1404d87ee00ee004807b006201a402482e90816015c01d809f04f500ee2938cf305be00ec35d804c80770a5431b847304ca00ea026c1c5001a0132027c04f05d1002603e8069009201ec15b82e904f60a340de85b3130e0b7c46d85e10a4e060401880fd02c600a4039800903c610a4040c03d026501fe2dd827a80130ec42d980310e76058c2f087d90a1e149c102870d0e4a0bcc004859d174d01f617480cf04f501ee23a827a80d301a413d406f860e112c184406980921b641ed82e9051a033c0de86bb0016092c031847280930ba4024804f84f60a3406781bd0016018c027404984f60124671801313120ba46758cf31a9a09e414680cf08ea06f400583c305ee1b4c3e1885705fa104403d88090ffa1fb4273880280930ba413d828d019e06f4005806304f6002c17481bd019e0a3404782b10122234446f888700d2236201ec2e9015a236c01e842503e609e45ef403d884a1cec0f98c7308060fb428c8c6918aa01241728123024e03f45d1402f807a03f2014c029005d00460ed801080b7076c02d404383b6010a035c1db0169014e0ed845a8097076c145404183b60f4a01dc1db0bdd009e0ed887c804311fc1f2806b0b3a2e92001cb310006108c59e4003808200842ce873b0a222cc40258afd0842104c59c8b330aca32cc3c887950e821b943638b35000600ec57d80271bd1012e2128b3080830fe4598403f948a107a010cc4300de02440968c5107f62cec2108c4f00a606c40c5802118a619ec32b80c10fed008601f8c29025a01bc2108c4f0826311c029803b00823124293818b012206c41fd8b3b03b603bc07f86290c46021c62586790a06049c23583cd07ba214c00f8111004101060488465009609d402080f080a7104c6238421189e01bc1fd8b3b004a04b4628873b0182026c0298bdc80df01f45b6403f98860fdc1fd8b3b007e)) (q (ReplayFast.packedGroup 3 0x4741ab40018002001c4bf400185d20004198800d092a17fc0ef8003099233943b987a302fa09ec2dc80cf037a039c17788df00162342000c2e904f6003424a85ff03be000c0088001105e002600e859d00e90006004800d000605f41778013001e233c00082da801f17fc2ee800f0005004613d8003001a194412d801105de215c009c6b110220192008c00d092a077c00184c919ca1dc43a887750f561ac439d87eb00ca36043af87fb004a06e414b82430b36172c410803f08710026009827b000600340ef84c919ca1dd43d58495002205f400a825b001100462f3833b00210026009827b001a077c00184c919ca) (q (ReplayFast.packedGroup 2 0x1400187ef05de221a002c0bb001200340018007000a16ec12687e50eea1eac4bf882f0fd61fec4c5824280130a3419880050b760934001800905de237a004c00d03ca000c004897e800f000400684b9098e12ec007827b0016001c453400f801a131c000873b112202ec48b400b91fa190c05d88a0800f) (ReplayFast.packedGroup 0 0xbf4174827b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18930 : (runProg 6 (evenMask 217) (s18930,get4 s18930 0) p18930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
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
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h34 h84 h88 h90 h100 h102 h104 h106
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18930 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4777 u72 72) u84 84) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z885 u26 26),Z6056,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u100 Z1860 100),(R Z7343 u34 34),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z3073⟩,⟨⟨(R u65 Z225 65),(R Z5044 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1083,(R Z6454 u34 34),Z1083,Z1083⟩,Z2238,(R u63 Z3237 63)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5312 u84 84),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1260 u26 26),Z6727,(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u113 Z2527 113),Z3460⟩,⟨⟨Z683,(R (R (R Z5585 u26 26) u90 90) u120 120),Z683,Z683⟩,⟨Z1516,Z7048,Z1516,Z1516⟩,(R Z2776 u38 38),Z3773⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z4818 u26 26) u72 72) u90 90) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z940,Z6124,Z940,Z940⟩,⟨(R u104 (R u102 Z1961 102) 104),Z7631,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,Z3109⟩,⟨⟨Z281,(R (R Z5110 u26 26) u90 90),Z281,Z281⟩,⟨Z1111,(R Z6546 u34 34),Z1111,Z1111⟩,(R u100 Z2277 100),(R u127 Z3261 127)⟩,⟨⟨(R u79 Z557 79),(R Z5398 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1376,Z6767,Z1376,Z1376⟩,(R u113 Z2571 113),Z3525⟩,⟨⟨Z714,(R (R Z5844 u106 106) u120 120),Z714,Z714⟩,⟨Z1553,(R Z7132 u34 34),Z1553,Z1553⟩,(R Z2880 u40 40),Z3843⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4891 u72 72) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z979,Z6212,Z979,Z979⟩,⟨Z2089,(R Z7689 u34 34),Z2089,Z2089⟩,(R u127 Z3152 127)⟩,⟨⟨(R u24 Z365 24),(R (R Z5204 u84 84) u112 112),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1168,Z6588,Z1168,Z1168⟩,Z2354,Z3318⟩,⟨⟨Z602,(R Z5496 u120 120),Z602,Z602⟩,⟨Z1412,(R Z6843 u34 34),Z1412,Z1412⟩,(R u113 Z2622 113),Z3642⟩,⟨⟨(R u79 Z744 79),(R (R Z5870 u112 112) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1656 u88 88),Z7179,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u113 Z2958 113),Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4935 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1051,Z6288,Z1051,Z1051⟩,⟨Z2140,(R Z7755 u34 34),Z2140,Z2140⟩,Z3200⟩,⟨⟨(R u65 Z452 65),(R Z5247 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u24 Z1194 24),Z6672,(R u24 Z1194 24),(R u24 Z1194 24)⟩,(R u127 (R u79 Z2443 79) 127),Z3375⟩,⟨⟨(R u15 Z620 15),(R (R (R Z5539 u26 26) u90 90) u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1465,(R Z6922 u34 34),Z1465,Z1465⟩,(R (R Z2695 u84 84) u120 120),Z3718⟩,⟨⟨(R u15 Z763 15),Z5996,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1800 100),(R Z7254 u34 34),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R (R Z3016 u90 90) u106 106),(R Z4681 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4783 u72 72) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z889 u26 26),Z6068,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u100 Z1864 100),(R Z7359 u34 34),(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z3087⟩,⟨⟨(R u65 Z237 65),(R Z5062 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1087 24),Z6474,(R u24 Z1087 24),(R u24 Z1087 24)⟩,Z2243,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z518 15),(R (R Z5327 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1283 u90 90),Z6737,(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u113 Z2537 113),Z3488⟩,⟨⟨Z690,(R Z5740 u120 120),Z690,Z690⟩,⟨Z1529,Z7065,Z1529,Z1529⟩,(R u102 Z2789 102),Z3795⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4822 u26 26) u72 72) u90 90) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),Z6140,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z7640,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,Z3113⟩,⟨⟨(R u102 Z291 102),Z5116,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1121,(R Z6554 u34 34),Z1121,Z1121⟩,Z2300,(R u63 Z3266 63)⟩,⟨⟨Z581,(R Z5409 u120 120),Z581,Z581⟩,⟨Z1389,Z6817,Z1389,Z1389⟩,(R u113 Z2576 113),Z3555⟩,⟨⟨Z718,(R (R Z5848 u106 106) u112 112),Z718,Z718⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7136 u34 34),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u49 Z2927 49),Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4897 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z983 24),Z6232,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2107,Z7720,Z2107,Z2107⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z415 1),(R Z5209 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1177 u88 88),Z6608,(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2361,Z3324⟩,⟨⟨Z606,(R Z5507 u120 120),Z606,Z606⟩,⟨Z1426,(R Z6847 u34 34),Z1426,Z1426⟩,(R u113 Z2633 113),Z3665⟩,⟨⟨(R u79 Z748 79),Z5934,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7185,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2977,(R (R (R Z3996 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨Z162,(R (R Z4968 u26 26) u90 90),Z162,Z162⟩,⟨Z1063,Z6314,Z1063,Z1063⟩,⟨Z2148,(R Z7759 u34 34),Z2148,Z2148⟩,Z3215⟩,⟨⟨(R Z480 u26 26),(R (R Z5292 u84 84) u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u24 Z1198 24),Z6688,(R u24 Z1198 24),(R u24 Z1198 24)⟩,Z2477,Z3395⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1479,(R Z6972 u34 34),Z1479,Z1479⟩,(R u49 Z2712 49),Z3730⟩,⟨⟨(R u79 Z785 79),Z6018,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1848 100),Z7285,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u63 Z3036 63),(R Z4735 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4788 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z6088,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1923 u103 103),Z7391,(R Z1923 u103 103),(R Z1923 u103 103)⟩,Z3095⟩,⟨⟨Z247,(R (R Z5074 u26 26) u90 90),Z247,Z247⟩,⟨(R u24 Z1092 24),(R Z6496 u34 34),(R u24 Z1092 24),(R u24 Z1092 24)⟩,Z2249,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z539 79),(R (R (R Z5336 u26 26) u90 90) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1341,Z6745,Z1341,Z1341⟩,(R u49 Z2542 49),Z3495⟩,⟨⟨Z695,(R (R Z5818 u103 103) u106 106),Z695,Z695⟩,⟨Z1540,Z7115,Z1540,Z1540⟩,(R u63 Z2814 63),Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4856 u72 72) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,Z6160,Z969,Z969⟩,⟨(R u102 Z1969 102),(R Z7647 u34 34),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3119⟩,⟨⟨(R u15 Z305 15),(R (R Z5174 u106 106) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1125 u88 88),(R Z6562 u34 34),(R Z1125 u88 88),(R Z1125 u88 88)⟩,Z2342,(R u63 Z3272 63)⟩,⟨⟨Z589,(R (R Z5419 u26 26) u90 90),Z589,Z589⟩,⟨Z1394,(R Z6829 u34 34),Z1394,Z1394⟩,(R u49 Z2596 49),Z3589⟩,⟨⟨Z722,(R Z5853 u112 112),Z722,Z722⟩,⟨Z1606,Z7165,Z1606,Z1606⟩,(R u113 Z2940 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4907 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z987 24),(R Z6256 u34 34),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2125,Z7730,Z2125,Z2125⟩,Z3177⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5223 u26 26) u84 84) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1185 24),Z6620,(R u24 Z1185 24),(R u24 Z1185 24)⟩,(R u102 Z2383 102),Z3351⟩,⟨⟨Z610,(R (R Z5520 u26 26) u90 90),Z610,Z610⟩,⟨(R (R Z1441 u84 84) u90 90),Z6889,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,Z2647,Z3680⟩,⟨⟨(R u79 Z752 79),Z5960,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7226,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2989 u26 26),(R (R (R Z4409 u26 26) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R (R Z4975 u26 26) u90 90) u112 112),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1074,(R Z6410 u34 34),Z1074,Z1074⟩,⟨Z2191,(R Z7763 u34 34),Z2191,Z2191⟩,Z3222⟩,⟨⟨(R Z484 u26 26),(R (R Z5297 u84 84) u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u24 Z1202 24),Z6700,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u49 Z2510 49),Z3418⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1495,(R Z6996 u34 34),Z1495,Z1495⟩,(R u113 Z2738 113),Z3758⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6028,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1852 100),Z7290,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u127 Z3050 127),(R Z4757 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4812 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,Z6096,Z934,Z934⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z7591 u34 34),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z3100⟩,⟨⟨(R Z270 u38 38),(R (R Z5103 u26 26) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1107,(R Z6534 u34 34),Z1107,Z1107⟩,Z2258,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z550 79),(R Z5349 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1364,(R Z6754 u34 34),Z1364,Z1364⟩,(R u49 Z2548 49),Z3505⟩,⟨⟨Z705,(R (R Z5840 u106 106) u120 120),Z705,Z705⟩,⟨(R Z1547 u90 90),Z7125,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R (R Z2855 u103 103) u120 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4886 u72 72) u106 106) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z974,(R Z6194 u34 34),Z974,Z974⟩,⟨(R Z2001 u40 40),(R Z7651 u34 34),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3123⟩,⟨⟨(R u79 Z343 79),Z5186,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1130 24),Z6570,(R u24 Z1130 24),(R u24 Z1130 24)⟩,Z2348,(R u127 Z3294 127)⟩,⟨⟨Z594,(R (R Z5430 u26 26) u90 90),Z594,Z594⟩,⟨Z1402,Z6835,Z1402,Z1402⟩,(R u49 Z2608 49),Z3602⟩,⟨⟨(R u15 Z735 15),(R (R Z5863 u112 112) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1645,Z7175,Z1645,Z1645⟩,(R u113 Z2952 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4930 u84 84) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,Z6276,Z1023,Z1023⟩,⟨(R Z2134 u106 106),(R Z7742 u34 34),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3195⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5231 u26 26) u84 84) u90 90) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1189 24),Z6656,(R u24 Z1189 24),(R u24 Z1189 24)⟩,(R u63 (R u15 Z2411 15) 63),Z3357⟩,⟨⟨Z614,(R (R Z5531 u26 26) u90 90),Z614,Z614⟩,⟨(R (R Z1446 u84 84) u90 90),Z6900,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R Z2670 u36 36),Z3701⟩,⟨⟨(R u15 Z759 15),Z5980,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1783,Z7237,Z1783,Z1783⟩,Z3002,(R Z4653 u106 106)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5037 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1078 24),Z6436,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2204,(R Z7767 u34 34),Z2204,Z2204⟩,Z3227⟩,⟨⟨(R Z506 u90 90),(R (R Z5308 u84 84) u112 112),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1247,Z6712,Z1247,Z1247⟩,(R u49 Z2518 49),Z3451⟩,⟨⟨(R u79 Z660 79),(R (R Z5580 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1500,Z7031,Z1500,Z1500⟩,(R u113 Z2745 113),Z3762⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6040,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z7338,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,(R u127 Z3061 127),(R (R Z4769 u72 72) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4780 u72 72) u84 84) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z886 u26 26),Z6060,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z7353 u34 34),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,Z3082⟩,⟨⟨(R u65 Z226 65),Z5045,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1084,(R Z6456 u34 34),Z1084,Z1084⟩,Z2240,(R u63 Z3241 63)⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z5313 u26 26) u90 90),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1273,Z6731,Z1273,Z1273⟩,(R u113 Z2530 113),Z3462⟩,⟨⟨Z686,(R Z5605 u120 120),Z686,Z686⟩,⟨(R Z1522 u26 26),Z7050,(R Z1522 u26 26),(R Z1522 u26 26)⟩,(R Z2777 u38 38),Z3774⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z4819 u26 26) u72 72) u90 90) u106 106),Z35,Z35⟩,⟨Z941,Z6128,Z941,Z941⟩,⟨(R u104 (R u102 Z1962 102) 104),Z7632,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,Z3110⟩,⟨⟨(R u102 Z282 102),(R (R (R Z5111 u26 26) u90 90) u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1112,(R Z6548 u34 34),Z1112,Z1112⟩,(R u100 Z2288 100),(R u127 Z3263 127)⟩,⟨⟨Z565,(R (R Z5400 u106 106) u120 120),Z565,Z565⟩,⟨Z1381,(R Z6769 u34 34),Z1381,Z1381⟩,(R u113 Z2572 113),Z3546⟩,⟨⟨Z715,(R Z5845 u106 106),Z715,Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7133 u34 34),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2912,Z3847⟩⟩,⟨⟨⟨Z87,(R Z4892 u72 72),Z87,Z87⟩,⟨Z980,Z6220,Z980,Z980⟩,⟨Z2095,(R Z7694 u34 34),Z2095,Z2095⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z375 u40 40),(R (R Z5205 u84 84) u120 120),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1171,Z6592,Z1171,Z1171⟩,Z2355,Z3320⟩,⟨⟨Z603,(R Z5500 u120 120),Z603,Z603⟩,⟨Z1413,(R Z6844 u34 34),Z1413,Z1413⟩,(R u113 Z2623 113),Z3645⟩,⟨⟨(R u79 Z745 79),(R Z5914 u34 34),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1657 u88 88),Z7182,(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2961,Z3885⟩⟩,⟨⟨⟨Z141,(R Z4949 u120 120),Z141,Z141⟩,⟨Z1052,Z6292,Z1052,Z1052⟩,⟨Z2142,(R Z7756 u34 34),Z2142,Z2142⟩,Z3201⟩,⟨⟨Z455,(R (R Z5254 u84 84) u112 112),Z455,Z455⟩,⟨(R u24 Z1195 24),Z6676,(R u24 Z1195 24),(R u24 Z1195 24)⟩,(R u127 (R u79 Z2446 79) 127),Z3376⟩,⟨⟨(R u15 Z621 15),(R (R Z5540 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1470,Z6944,Z1470,Z1470⟩,Z2700,Z3719⟩,⟨⟨(R u15 Z765 15),Z6008,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1817 u103 103),(R Z7255 u34 34),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z3017 u90 90) u106 106),Z4689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4784 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z909,Z6072,Z909,Z909⟩,⟨(R u100 Z1868 100),(R Z7360 u34 34),(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z3089⟩,⟨⟨(R u65 Z238 65),(R (R Z5066 u84 84) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1088 24),Z6476,(R u24 Z1088 24),(R u24 Z1088 24)⟩,Z2245,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z519 15),(R (R Z5329 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1285 u90 90),(R Z6738 u34 34),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u113 Z2538 113),Z3489⟩,⟨⟨Z691,(R Z5744 u120 120),Z691,Z691⟩,⟨Z1534,(R Z7097 u34 34),Z1534,Z1534⟩,(R u102 Z2798 102),Z3797⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z965 u84 84),Z6148,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z7642,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,Z3115⟩,⟨⟨(R u102 Z292 102),(R Z5145 u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1122,(R Z6556 u34 34),Z1122,Z1122⟩,Z2318,(R u63 Z3267 63)⟩,⟨⟨Z585,(R (R Z5412 u112 112) u120 120),Z585,Z585⟩,⟨Z1390,(R Z6819 u34 34),Z1390,Z1390⟩,(R u113 Z2577 113),Z3560⟩,⟨⟨Z719,(R (R Z5849 u106 106) u112 112),Z719,Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7151,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2929 49),Z3860⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4899 u72 72) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z984,Z6244,Z984,Z984⟩,⟨Z2108,Z7724,Z2108,Z2108⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z423 1),(R Z5210 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1179 u88 88),Z6612,(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2364,Z3325⟩,⟨⟨Z607,(R (R Z5510 u26 26) u90 90),Z607,Z607⟩,⟨Z1427,Z6878,Z1427,Z1427⟩,(R u113 Z2634 113),Z3666⟩,⟨⟨(R u79 Z749 79),Z5938,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7186,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2979,(R (R (R Z4198 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4972 u26 26) u90 90) u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1070,Z6336,Z1070,Z1070⟩,⟨Z2149,(R Z7760 u34 34),Z2149,Z2149⟩,Z3216⟩,⟨⟨Z481,(R (R (R Z5294 u84 84) u106 106) u112 112),Z481,Z481⟩,⟨(R u24 Z1199 24),Z6690,(R u24 Z1199 24),(R u24 Z1199 24)⟩,(R Z2478 u40 40),Z3412⟩,⟨⟨(R u79 Z646 79),(R (R (R (R Z5568 u26 26) u90 90) u106 106) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1481,Z6977,Z1481,Z1481⟩,(R u49 Z2717 49),Z3733⟩,⟨⟨(R u79 Z787 79),Z6020,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z7286,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R u63 Z3037 63),(R (R (R Z4737 u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4795 u72 72) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z915 u90 90),Z6090,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z7395,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,Z3096⟩,⟨⟨Z261,Z5083,Z261,Z261⟩,⟨Z1093,Z6520,Z1093,Z1093⟩,Z2252,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z543 79),(R (R (R Z5337 u26 26) u90 90) u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1343,Z6747,Z1343,Z1343⟩,(R u49 Z2543 49),Z3496⟩,⟨⟨Z702,(R (R Z5828 u103 103) u112 112),Z702,Z702⟩,⟨Z1541,Z7116,Z1541,Z1541⟩,(R u63 Z2824 63),Z3813⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4883 u72 72) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z971 24),Z6164,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1975 102),(R Z7648 u34 34),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3120⟩,⟨⟨(R u15 Z309 15),(R Z5176 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1126 u88 88),(R Z6564 u34 34),(R Z1126 u88 88),(R Z1126 u88 88)⟩,Z2344,(R u63 Z3273 63)⟩,⟨⟨Z590,(R (R Z5420 u26 26) u90 90),Z590,Z590⟩,⟨Z1399,Z6831,Z1399,Z1399⟩,(R u49 Z2597 49),Z3591⟩,⟨⟨Z723,Z5855,Z723,Z723⟩,⟨(R u24 Z1617 24),Z7167,(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u113 Z2943 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4914 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z988 24),Z6260,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z2130 u106 106),Z7731,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3183⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5224 u26 26) u84 84) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u24 Z1186 24),Z6622,(R u24 Z1186 24),(R u24 Z1186 24)⟩,(R u102 Z2394 102),Z3352⟩,⟨⟨Z611,(R (R Z5521 u26 26) u90 90),Z611,Z611⟩,⟨(R (R Z1442 u84 84) u90 90),Z6890,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2665,Z3684⟩,⟨⟨(R u79 Z753 79),Z5962,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z7228 u34 34),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,(R Z2990 u26 26),(R (R (R Z4410 u26 26) u90 90) u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R (R Z4976 u26 26) u90 90) u120 120),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1075,(R Z6412 u34 34),Z1075,Z1075⟩,⟨Z2192,(R Z7764 u34 34),Z2192,Z2192⟩,Z3223⟩,⟨⟨(R Z485 u26 26),(R (R Z5299 u84 84) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u24 Z1203 24),Z6702,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u49 Z2511 49),Z3420⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5574 u26 26) u90 90) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1496,(R Z6998 u34 34),Z1496,Z1496⟩,(R u113 Z2739 113),Z3759⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6032,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1853 100),(R Z7297 u34 34),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u127 Z3051 127),(R (R Z4765 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4813 u26 26) u72 72) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,Z6100,Z935,Z935⟩,⟨(R u102 Z1955 102),(R Z7595 u34 34),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3101⟩,⟨⟨(R Z271 u38 38),(R (R Z5104 u26 26) u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1108,(R Z6536 u34 34),Z1108,Z1108⟩,Z2261,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z551 79),(R Z5360 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1366,Z6759,Z1366,Z1366⟩,(R u49 Z2550 49),Z3517⟩,⟨⟨Z709,(R Z5841 u106 106),Z709,Z709⟩,⟨(R Z1548 u90 90),Z7126,(R Z1548 u90 90),(R Z1548 u90 90)⟩,(R u24 Z2863 24),Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4887 u72 72) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z975 24),(R Z6196 u34 34),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z2002 u40 40),Z7655,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3128 63)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5189 u112 112),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1141,Z6572,Z1141,Z1141⟩,Z2349,(R u127 Z3297 127)⟩,⟨⟨Z595,Z5431,Z595,Z595⟩,⟨Z1403,Z6836,Z1403,Z1403⟩,(R u49 Z2609 49),Z3613⟩,⟨⟨(R u15 Z741 15),(R Z5864 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1653 u88 88),Z7176,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u113 Z2953 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4931 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1045,Z6280,Z1045,Z1045⟩,⟨Z2135,(R Z7746 u34 34),Z2135,Z2135⟩,Z3196⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5232 u26 26) u84 84) u90 90) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1190 24),Z6660,(R u24 Z1190 24),(R u24 Z1190 24)⟩,(R u63 (R u15 Z2417 15) 63),Z3359⟩,⟨⟨Z615,(R (R (R Z5535 u26 26) u90 90) u106 106),Z615,Z615⟩,⟨Z1447,Z6901,Z1447,Z1447⟩,(R Z2671 u36 36),Z3703⟩,⟨⟨(R u15 Z760 15),Z5984,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1788 u36 36),Z7243,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z3013 u90 90),(R (R Z4661 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5038 u106 106) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u24 Z1079 24),Z6440,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2212,(R Z7768 u34 34),Z2212,Z2212⟩,Z3228⟩,⟨⟨(R Z507 u106 106),(R (R Z5309 u84 84) u112 112),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1248,Z6713,Z1248,Z1248⟩,(R u49 Z2524 49),Z3452⟩,⟨⟨Z669,(R (R (R (R Z5581 u26 26) u90 90) u112 112) u120 120),Z669,Z669⟩,⟨Z1503,Z7033,Z1503,Z1503⟩,Z2753,Z3763⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6042,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z7340,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u127 Z3062 127),(R (R (R (R Z4770 u26 26) u72 72) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4781 u72 72) u84 84) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z887,(R Z6062 u34 34),Z887,Z887⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z7356 u34 34),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,Z3085⟩,⟨⟨(R u65 Z232 65),(R Z5052 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1085,Z6460,Z1085,Z1085⟩,Z2241,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z513 15),Z5316,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1274,Z6732,Z1274,Z1274⟩,(R u113 Z2531 113),Z3465⟩,⟨⟨Z688,(R (R Z5683 u103 103) u112 112),Z688,Z688⟩,⟨(R Z1525 u26 26),Z7051,(R Z1525 u26 26),(R Z1525 u26 26)⟩,(R Z2778 u38 38),Z3793⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4820 u26 26) u72 72) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z960,(R Z6130 u34 34),Z960,Z960⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z7633 u34 34),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3111⟩,⟨⟨(R u102 Z283 102),(R (R (R Z5112 u26 26) u90 90) u120 120),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1119,(R Z6550 u34 34),Z1119,Z1119⟩,(R (R Z2291 u106 106) u112 112),Z3264⟩,⟨⟨Z579,(R Z5405 u120 120),Z579,Z579⟩,⟨Z1382,Z6774,Z1382,Z1382⟩,(R u113 Z2574 113),Z3547⟩,⟨⟨Z716,(R Z5846 u106 106),Z716,Z716⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7134 u34 34),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2920 49),Z3848⟩⟩,⟨⟨⟨Z88,(R (R Z4894 u72 72) u112 112),Z88,Z88⟩,⟨(R u24 Z981 24),Z6222,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2096,(R Z7695 u34 34),Z2096,Z2096⟩,(R u127 Z3154 127)⟩,⟨⟨Z406,(R Z5206 u84 84),Z406,Z406⟩,⟨Z1174,Z6596,Z1174,Z1174⟩,Z2358,Z3321⟩,⟨⟨Z604,Z5502,Z604,Z604⟩,⟨Z1414,(R Z6845 u34 34),Z1414,Z1414⟩,(R u113 Z2624 113),Z3649⟩,⟨⟨(R u79 Z746 79),(R Z5915 u34 34),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7183,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2965,Z3886⟩⟩,⟨⟨⟨Z147,(R (R Z4966 u26 26) u90 90),Z147,Z147⟩,⟨Z1053,(R Z6310 u34 34),Z1053,Z1053⟩,⟨Z2143,(R Z7757 u34 34),Z2143,Z2143⟩,Z3209⟩,⟨⟨Z459,(R Z5267 u84 84),Z459,Z459⟩,⟨(R u24 Z1196 24),Z6680,(R u24 Z1196 24),(R u24 Z1196 24)⟩,(R Z2475 u40 40),Z3378⟩,⟨⟨(R u15 Z622 15),(R (R Z5541 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1471,(R Z6961 u34 34),Z1471,Z1471⟩,(R u49 Z2706 49),Z3722⟩,⟨⟨(R u15 Z767 15),Z6012,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z7283,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u63 Z3024 63),Z4705⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4785 u26 26) u72 72) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z6080,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1887,(R Z7361 u34 34),Z1887,Z1887⟩,Z3091⟩,⟨⟨(R u65 Z239 65),(R (R Z5069 u84 84) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1089 24),Z6492,(R u24 Z1089 24),(R u24 Z1089 24)⟩,Z2246,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z525 15),(R (R (R Z5333 u26 26) u90 90) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1286 u90 90),Z6743,(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u113 Z2540 113),Z3491⟩,⟨⟨Z693,Z5746,Z693,Z693⟩,⟨Z1535,(R Z7108 u34 34),Z1535,Z1535⟩,(R u102 Z2799 102),Z3799⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),Z6152,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1967 102),(R Z7643 u34 34),(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z3117⟩,⟨⟨(R u102 Z293 102),(R Z5172 u106 106),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1123 u88 88),(R Z6558 u34 34),(R Z1123 u88 88),(R Z1123 u88 88)⟩,Z2319,(R u63 Z3269 63)⟩,⟨⟨Z587,(R Z5415 u120 120),Z587,Z587⟩,⟨Z1392,Z6824,Z1392,Z1392⟩,Z2594,Z3578⟩,⟨⟨Z720,(R (R Z5851 u106 106) u120 120),Z720,Z720⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7163,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u49 Z2930 49),Z3861⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4900 u72 72) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z985,Z6248,Z985,Z985⟩,⟨Z2121,Z7726,Z2121,Z2121⟩,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z424 1),(R Z5211 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1180 u88 88),Z6616,(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2367,Z3326⟩,⟨⟨Z608,(R (R (R Z5514 u26 26) u90 90) u106 106),Z608,Z608⟩,⟨Z1430,Z6879,Z1430,Z1430⟩,(R u113 Z2635 113),Z3668⟩,⟨⟨(R u79 Z750 79),Z5954,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7187,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2986,(R (R (R Z4200 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4973 u26 26) u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1071,Z6338,Z1071,Z1071⟩,⟨Z2152,(R Z7761 u34 34),Z2152,Z2152⟩,Z3220⟩,⟨⟨(R Z482 u26 26),(R (R (R Z5295 u84 84) u106 106) u120 120),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u24 Z1200 24),Z6692,(R u24 Z1200 24),(R u24 Z1200 24)⟩,(R Z2479 u40 40),Z3415⟩,⟨⟨(R u79 Z647 79),(R (R (R (R Z5569 u26 26) u90 90) u106 106) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1490,Z6989,Z1490,Z1490⟩,(R u49 Z2719 49),Z3735⟩,⟨⟨(R u79 Z790 79),Z6022,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z7287,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,(R u127 Z3045 127),(R (R Z4751 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4799 u26 26) u72 72) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z6092,Z917,Z917⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z7451 u34 34),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,Z3097⟩,⟨⟨Z268,(R (R Z5088 u26 26) u90 90),Z268,Z268⟩,⟨Z1094,Z6528,Z1094,Z1094⟩,Z2254,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z544 79),(R (R Z5338 u26 26) u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1349,Z6748,Z1349,Z1349⟩,(R u49 Z2545 49),Z3498⟩,⟨⟨Z703,(R Z5838 u106 106),Z703,Z703⟩,⟨Z1542,(R Z7118 u34 34),Z1542,Z1542⟩,(R u127 Z2847 127),Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4884 u72 72) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z972,Z6168,Z972,Z972⟩,⟨Z1989,(R Z7649 u34 34),Z1989,Z1989⟩,Z3121⟩,⟨⟨(R u15 Z314 15),(R Z5177 u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1128 u88 88),(R Z6566 u34 34),(R Z1128 u88 88),(R Z1128 u88 88)⟩,Z2345,(R u63 Z3274 63)⟩,⟨⟨Z591,(R (R (R Z5424 u26 26) u90 90) u106 106),Z591,Z591⟩,⟨Z1400,Z6833,Z1400,Z1400⟩,(R u49 Z2598 49),Z3595⟩,⟨⟨(R u15 Z727 15),Z5856,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1629,Z7171,Z1629,Z1629⟩,(R u113 Z2946 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4921 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z989 24),Z6264,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z2131 u106 106),(R Z7737 u34 34),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3189⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5228 u26 26) u84 84) u90 90) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1187 24),Z6624,(R u24 Z1187 24),(R u24 Z1187 24)⟩,(R (R Z2397 u106 106) u112 112),Z3353⟩,⟨⟨Z612,(R (R (R Z5525 u26 26) u90 90) u106 106),Z612,Z612⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z6891 u34 34),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R Z2668 u36 36),Z3688⟩,⟨⟨(R u79 Z755 79),Z5964,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z7233,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R Z2991 u26 26),(R (R (R Z4411 u26 26) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4978 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1076,Z6416,Z1076,Z1076⟩,⟨Z2193,(R Z7765 u34 34),Z2193,Z2193⟩,Z3224⟩,⟨⟨Z486,(R Z5301 u84 84),Z486,Z486⟩,⟨(R u24 Z1204 24),Z6704,(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u49 Z2514 49),Z3434⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1497,(R Z6999 u34 34),Z1497,Z1497⟩,(R u113 Z2743 113),Z3760⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6034,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1854 100),(R Z7322 u34 34),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u127 Z3056 127),(R Z4766 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4814 u26 26) u72 72) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,Z6104,Z938,Z938⟩,⟨(R u102 Z1956 102),(R Z7596 u34 34),(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z3106⟩,⟨⟨(R Z272 u38 38),(R (R (R Z5108 u26 26) u90 90) u106 106),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1109,(R Z6538 u34 34),Z1109,Z1109⟩,(R Z2266 u36 36),(R u127 Z3259 127)⟩,⟨⟨(R u79 Z555 79),(R Z5370 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1369,Z6760,Z1369,Z1369⟩,(R u113 Z2568 113),Z3519⟩,⟨⟨Z710,(R Z5842 u106 106),Z710,Z710⟩,⟨(R Z1549 u90 90),(R Z7129 u34 34),(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u24 Z2872 24),Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4888 u72 72) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z976 24),Z6200,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2083,Z7679,Z2083,Z2083⟩,(R u63 Z3140 63)⟩,⟨⟨Z354,(R (R (R Z5194 u26 26) u84 84) u90 90),Z354,Z354⟩,⟨Z1142,Z6580,Z1142,Z1142⟩,Z2351,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨Z599,(R Z5461 u120 120),Z599,Z599⟩,⟨Z1404,Z6837,Z1404,Z1404⟩,(R u49 Z2610 49),Z3618⟩,⟨⟨(R u79 Z742 79),(R Z5865 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1654 u88 88),Z7177,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2955 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4933 u84 84) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1046,Z6282,Z1046,Z1046⟩,⟨Z2137,(R Z7747 u34 34),Z2137,Z2137⟩,Z3197⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5233 u26 26) u84 84) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u24 Z1191 24),Z6664,(R u24 Z1191 24),(R u24 Z1191 24)⟩,(R u63 (R u15 Z2420 15) 63),Z3372⟩,⟨⟨Z616,(R (R Z5537 u26 26) u90 90),Z616,Z616⟩,⟨Z1452,Z6902,Z1452,Z1452⟩,(R u100 Z2681 100),Z3706⟩,⟨⟨(R u15 Z761 15),(R Z5990 u34 34),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1789 u36 36),Z7245,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R Z3014 u90 90) u106 106),(R Z4665 u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5039 u106 106) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1080 24),Z6442,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2214,Z7790,Z2214,Z2214⟩,Z3229⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z5310 u84 84) u120 120),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1256 u26 26),Z6720,(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R u113 Z2525 113),Z3456⟩,⟨⟨Z671,(R (R (R Z5583 u26 26) u90 90) u112 112),Z671,Z671⟩,⟨Z1504,Z7037,Z1504,Z1504⟩,Z2764,Z3764⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6044,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1858 100),Z7341,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u127 Z3063 127),(R (R Z4772 u72 72) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4782 u72 72) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z888 u26 26),(R Z6064 u34 34),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z7357 u34 34),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,Z3086⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5059 u26 26) u84 84) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1086,Z6464,Z1086,Z1086⟩,Z2242,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z517 15),(R Z5324 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1282 u90 90),Z6736,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u113 Z2534 113),Z3467⟩,⟨⟨Z689,(R (R Z5735 u106 106) u120 120),Z689,Z689⟩,⟨Z1528,(R Z7058 u34 34),Z1528,Z1528⟩,(R Z2779 u38 38),Z3794⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4821 u26 26) u72 72) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,(R Z6132 u34 34),Z961,Z961⟩,⟨(R u104 (R u102 Z1964 102) 104),Z7638,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,Z3112⟩,⟨⟨Z290,(R (R Z5114 u26 26) u90 90),Z290,Z290⟩,⟨Z1120,(R Z6552 u34 34),Z1120,Z1120⟩,Z2295,(R u63 Z3265 63)⟩,⟨⟨Z580,(R Z5408 u112 112),Z580,Z580⟩,⟨Z1388,Z6776,Z1388,Z1388⟩,(R u113 Z2575 113),Z3553⟩,⟨⟨Z717,(R (R (R Z5847 u106 106) u112 112) u120 120),Z717,Z717⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7135 u34 34),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2921 49),Z3849⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4895 u72 72) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z982 24),Z6228,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2104,Z7709,Z2104,Z2104⟩,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5208 u26 26) u84 84) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1176 u88 88),Z6600,(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2360,Z3322⟩,⟨⟨Z605,(R (R Z5503 u112 112) u120 120),Z605,Z605⟩,⟨(R Z1415 u26 26),(R Z6846 u34 34),(R Z1415 u26 26),(R Z1415 u26 26)⟩,(R u113 Z2632 113),Z3661⟩,⟨⟨(R u79 Z747 79),Z5918,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7184,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2971,(R (R (R Z3994 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨Z158,(R (R Z4967 u26 26) u90 90),Z158,Z158⟩,⟨Z1057,(R Z6312 u34 34),Z1057,Z1057⟩,⟨Z2146,(R Z7758 u34 34),Z2146,Z2146⟩,Z3210⟩,⟨⟨Z472,(R (R (R Z5288 u84 84) u103 103) u112 112),Z472,Z472⟩,⟨(R u24 Z1197 24),Z6684,(R u24 Z1197 24),(R u24 Z1197 24)⟩,(R Z2476 u40 40),Z3380⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5566 u26 26) u90 90) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1478,Z6970,Z1478,Z1478⟩,(R u49 Z2707 49),Z3724⟩,⟨⟨(R u15 Z768 15),Z6016,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1846 100),Z7284,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u63 Z3025 63),(R (R Z4734 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4786 u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z6084,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1896 u38 38),Z7389,(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3094⟩,⟨⟨Z244,(R Z5072 u84 84),Z244,Z244⟩,⟨(R u24 Z1091 24),(R Z6494 u34 34),(R u24 Z1091 24),(R u24 Z1091 24)⟩,Z2248,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5335 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1287,Z6744,Z1287,Z1287⟩,Z2541,Z3493⟩,⟨⟨Z694,(R Z5751 u120 120),Z694,Z694⟩,⟨Z1536,Z7110,Z1536,Z1536⟩,(R Z2801 u120 120),Z3800⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),Z6156,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1968 102),(R Z7646 u34 34),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3118⟩,⟨⟨(R Z294 u72 72),(R Z5173 u106 106),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1124 u88 88),(R Z6560 u34 34),(R Z1124 u88 88),(R Z1124 u88 88)⟩,Z2328,(R u63 Z3270 63)⟩,⟨⟨Z588,(R Z5416 u120 120),Z588,Z588⟩,⟨Z1393,Z6826,Z1393,Z1393⟩,(R u49 Z2595 49),Z3585⟩,⟨⟨Z721,(R Z5852 u106 106),Z721,Z721⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7164,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2932 49),Z3863⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4902 u72 72) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z986,(R Z6254 u34 34),Z986,Z986⟩,⟨Z2122,Z7727,Z2122,Z2122⟩,Z3175⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5222 u26 26) u84 84) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u24 Z1184 24),Z6618,(R u24 Z1184 24),(R u24 Z1184 24)⟩,(R u102 Z2382 102),Z3327⟩,⟨⟨Z609,(R (R (R Z5518 u26 26) u90 90) u120 120),Z609,Z609⟩,⟨Z1439,Z6880,Z1439,Z1439⟩,(R u113 Z2636 113),Z3670⟩,⟨⟨(R u79 Z751 79),Z5956,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7200,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2988 u26 26),(R (R Z4239 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4974 u26 26) u90 90),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1072,Z6342,Z1072,Z1072⟩,⟨Z2155,(R Z7762 u34 34),Z2155,Z2155⟩,Z3221⟩,⟨⟨(R Z483 u26 26),(R (R Z5296 u84 84) u106 106),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u24 Z1201 24),Z6696,(R u24 Z1201 24),(R u24 Z1201 24)⟩,(R u49 Z2509 49),Z3417⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1494,(R Z6995 u34 34),Z1494,Z1494⟩,(R u113 Z2733 113),Z3756⟩,⟨⟨(R (R Z810 u72 72) u112 112),Z6024,(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z7289,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u127 Z3049 127),(R (R (R Z4754 u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4810 u72 72) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,Z6094,Z922,Z922⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z7578 u34 34),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,Z3099⟩,⟨⟨(R Z269 u38 38),Z5090,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1095,Z6532,Z1095,Z1095⟩,Z2255,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z545 79),(R (R Z5339 u26 26) u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1355,Z6752,Z1355,Z1355⟩,(R u49 Z2546 49),Z3500⟩,⟨⟨Z704,(R (R Z5839 u106 106) u112 112),Z704,Z704⟩,⟨Z1546,Z7120,Z1546,Z1546⟩,(R u127 Z2850 127),Z3817⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4885 u72 72) u106 106) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,Z6172,Z973,Z973⟩,⟨Z1990,(R Z7650 u34 34),Z1990,Z1990⟩,Z3122⟩,⟨⟨(R u79 Z340 79),(R Z5183 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1129,(R Z6568 u34 34),Z1129,Z1129⟩,Z2347,(R u127 Z3291 127)⟩,⟨⟨Z593,(R (R (R Z5428 u26 26) u90 90) u120 120),Z593,Z593⟩,⟨Z1401,Z6834,Z1401,Z1401⟩,(R u49 Z2607 49),Z3596⟩,⟨⟨(R u15 Z731 15),(R Z5859 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1644,Z7172,Z1644,Z1644⟩,(R u113 Z2947 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4923 u26 26) u84 84) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z990,Z6272,Z990,Z990⟩,⟨(R Z2133 u106 106),(R Z7739 u34 34),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3194⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5229 u26 26) u84 84) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1188 24),Z6628,(R u24 Z1188 24),(R u24 Z1188 24)⟩,Z2401,Z3355⟩,⟨⟨Z613,(R (R (R Z5529 u26 26) u90 90) u120 120),Z613,Z613⟩,⟨(R Z1445 u84 84),Z6898,(R Z1445 u84 84),(R Z1445 u84 84)⟩,Z2669,Z3697⟩,⟨⟨(R u79 Z757 79),Z5968,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,Z7235,Z1765,Z1765⟩,Z2992,(R (R (R Z4412 u26 26) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5008 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1077 24),Z6418,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2203,(R Z7766 u34 34),Z2203,Z2203⟩,Z3225⟩,⟨⟨Z496,(R (R (R Z5307 u84 84) u112 112) u120 120),Z496,Z496⟩,⟨Z1235,Z6708,Z1235,Z1235⟩,(R u49 Z2515 49),Z3437⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5578 u26 26) u90 90) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1499,(R Z7000 u34 34),Z1499,Z1499⟩,(R u113 Z2744 113),Z3761⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6036,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z7333 u34 34),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R u127 Z3057 127),(R Z4767 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4815 u26 26) u72 72) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z939,Z6112,Z939,Z939⟩,⟨(R u102 Z1959 102),Z7611,(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3108⟩,⟨⟨(R Z273 u38 38),(R (R Z5109 u26 26) u90 90),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1110,(R Z6540 u34 34),Z1110,Z1110⟩,(R u100 Z2276 100),(R u127 Z3260 127)⟩,⟨⟨(R u79 Z556 79),(R Z5397 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1375,Z6761,Z1375,Z1375⟩,(R u113 Z2569 113),Z3524⟩,⟨⟨Z711,(R (R Z5843 u106 106) u112 112),Z711,Z711⟩,⟨(R Z1552 u90 90),(R Z7131 u34 34),(R Z1552 u90 90),(R Z1552 u90 90)⟩,(R u24 Z2874 24),Z3842⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4890 u72 72) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z977 24),Z6204,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2084,Z7680,Z2084,Z2084⟩,(R u127 Z3151 127)⟩,⟨⟨Z364,(R Z5195 u84 84),Z364,Z364⟩,⟨Z1167,Z6584,Z1167,Z1167⟩,Z2352,Z3317⟩,⟨⟨Z600,(R (R Z5491 u106 106) u120 120),Z600,Z600⟩,⟨Z1411,(R Z6842 u34 34),Z1411,Z1411⟩,(R u113 Z2621 113),Z3620⟩,⟨⟨(R u79 Z743 79),(R Z5867 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1655,(R Z7178 u34 34),Z1655,Z1655⟩,(R u113 Z2956 113),Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4934 u84 84) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1048,Z6286,Z1048,Z1048⟩,⟨Z2139,(R Z7754 u34 34),Z2139,Z2139⟩,Z3198⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5234 u26 26) u84 84) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u24 Z1192 24),Z6668,(R u24 Z1192 24),(R u24 Z1192 24)⟩,(R u63 (R u15 Z2421 15) 63),Z3373⟩,⟨⟨Z617,(R (R (R Z5538 u26 26) u90 90) u112 112),Z617,Z617⟩,⟨Z1455,Z6915,Z1455,Z1455⟩,(R u100 Z2687 100),Z3716⟩,⟨⟨(R u15 Z762 15),(R Z5992 u34 34),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1799 100),(R Z7253 u34 34),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R Z3015 u90 90) u106 106),(R Z4669 u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5040 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1082,Z6444,Z1082,Z1082⟩,⟨Z2236,Z7845,Z2236,Z2236⟩,(R u63 Z3233 63)⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z5311 u84 84) u120 120),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1259 u26 26),(R Z6721 u34 34),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2526 113),Z3458⟩,⟨⟨Z676,(R (R (R Z5584 u26 26) u90 90) u120 120),Z676,Z676⟩,⟨Z1510,(R Z7043 u34 34),Z1510,Z1510⟩,Z2775,Z3765⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6050,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1859 100),Z7342,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z3071,(R (R Z4773 u72 72) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18930 ok18930)
