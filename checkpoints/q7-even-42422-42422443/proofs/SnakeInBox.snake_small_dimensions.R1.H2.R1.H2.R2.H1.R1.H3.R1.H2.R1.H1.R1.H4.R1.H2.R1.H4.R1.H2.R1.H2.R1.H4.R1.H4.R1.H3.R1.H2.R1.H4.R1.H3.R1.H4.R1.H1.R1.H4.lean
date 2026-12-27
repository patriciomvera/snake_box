import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s24716 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 810737553593761820) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 927847081589604376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470512451469747699730) (lf 1135039055815114848) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1007735) (lf 81366276538380) (lf 1007735) (lf 1007735))) (node (node (lf 5033271307) (lf 837768497676632116) (lf 5033271307) (lf 5033271307)) (node (lf 33538930286613) (lf 864776898415689756) (lf 33538930286613) (lf 33538930286613)) (node (lf 1135028616763637916) (lf 134155384815628) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3440927) (lf 1098959680723828756) (lf 3440927) (lf 3440927))) (node (node (lf 99516339626131) (lf 138552156905596) (lf 99516339626131) (lf 99516339626131)) (node (lf 105565532897460) (lf 6443155496) (lf 105565532897460) (lf 105565532897460)) (node (lf 62129454243881) (lf 860288695843356722) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178833) (lf 945863679390810148) (lf 3178833) (lf 3178833))) (node (node (lf 778273) (lf 918833289694183440) (lf 778273) (lf 778273)) (node (lf 1679557) (lf 112162668986426) (lf 1679557) (lf 1679557)) (node (lf 16846315731) (lf 1098987168514957382) (lf 16846315731) (lf 16846315731)) (node (lf 107214061027363) (lf 1044936275599523896) (lf 107214061027363) (lf 107214061027363)))) (node (node (node (lf 1597575) (lf 107212853477404) (lf 1597575) (lf 1597575)) (node (lf 10994736881380117200906) (lf 6443155480) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832672917) (lf 122604673597448) (lf 14832672917) (lf 14832672917)) (node (lf 9445859000902036996286) (lf 91262283989004) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5301739535) (lf 864791194952532022) (lf 5301739535) (lf 5301739535)) (node (lf 1098979476296319124) (lf 8855419025868775440412) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 843811) (lf 945837291984273428) (lf 843811) (lf 843811)) (node (lf 3260715) (lf 1044916484390223892) (lf 3260715) (lf 3260715))) (node (node (lf 12282159239) (lf 138551552344150) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026805) (lf 112161863761966) (lf 35738222026805) (lf 35738222026805)) (node (lf 2056427) (lf 105015708975160) (lf 2056427) (lf 2056427)) (node (lf 3490139) (lf 990883183660974118) (lf 3490139) (lf 3490139))) (node (node (lf 1826971) (lf 927820696129224720) (lf 1826971) (lf 1826971)) (node (lf 1613961) (lf 112163071918144) (lf 1613961) (lf 1613961)) (node (lf 16980549813) (lf 1099005860212703327) (lf 16980549813) (lf 16980549813)) (node (lf 878300893047848976) (lf 1098987168514752572) (lf 878300893047848976) (lf 878300893047848976)))) (node (node (node (lf 4630683653) (lf 10939449384) (lf 4630683653) (lf 4630683653)) (node (lf 1974417) (lf 981870486713860124) (lf 1974417) (lf 1974417)) (node (lf 67626072694859) (lf 1004413776705437704) (lf 67626072694859) (lf 67626072694859)) (node (lf 3219847) (lf 990893079265738764) (lf 3219847) (lf 3219847))) (node (node (lf 1140957193) (lf 107214866743354) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 98961818288168) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990851) (lf 122608700391460) (lf 1990851) (lf 1990851)) (node (lf 3277113) (lf 1044926379994693668) (lf 3277113) (lf 3277113))) (node (node (lf 10537361547) (lf 1135039058432458864) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 112162266333236) (lf 532543) (lf 532543)) (node (lf 7584211023) (lf 122609640030268) (lf 7584211023) (lf 7584211023)) (node (lf 3309929) (lf 990883183661121574) (lf 3309929) (lf 3309929))) (node (node (lf 6510092321) (lf 1080949679992307736) (lf 6510092321) (lf 6510092321)) (node (lf 8634004080183119200394) (lf 1080977173957705806) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13872528070710125199416) (lf 74769609555976) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 1080971122617221136))) (node (node (node (lf 13355786375) (lf 878304193596047406) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273753084066) (lf 810733702887145500) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725718605853) (lf 122607894986764) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260685) (lf 891794094777729044) (lf 3260685) (lf 3260685))) (node (node (lf 12013707411) (lf 1080971125838446656) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 105558888153128) (lf 66524279136297) (lf 66524279136297)) (node (lf 7449944167) (lf 1004413778718703654) (lf 7449944167) (lf 7449944167)) (node (lf 3227973) (lf 101159096746020) (lf 3227973) (lf 3227973))) (node (node (lf 33537050976269) (lf 7600761199080276983824) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231119008) (lf 9298239976024551850036) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1657395039200723048) (lf 990899682979577924) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3506553) (lf 111055640952874) (lf 3506553) (lf 3506553))) (node (node (lf 10773348921001831055364) (lf 819754091852234776) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 113813078204559) (lf 1135039061183922288) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926889558077) (lf 1044909887320309768) (lf 70926889558077) (lf 70926889558077)) (lf 13691543576)))) (node (node (node (node (lf 155655) (lf 837759151358033948) (lf 155655) (lf 155655)) (node (lf 31338833174537) (lf 105561169854488) (lf 31338833174537) (lf 31338833174537)) (node (lf 1810643) (lf 14965792804) (lf 1810643) (lf 1810643)) (node (lf 2105595) (lf 91262015537164) (lf 2105595) (lf 2105595))) (node (node (lf 13624270987) (lf 112163273736244) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864341) (lf 981896879422521372) (lf 64325255864341) (lf 64325255864341)) (node (lf 778327) (lf 860285395295158292) (lf 778327) (lf 778327)) (node (lf 3195173) (lf 8560090972305744085012) (lf 3195173) (lf 3195173))) (node (node (lf 12147990677) (lf 1080977171206242382) (lf 12147990677) (lf 12147990677)) (node (lf 1531963) (lf 119854821228584) (lf 1531963) (lf 1531963)) (node (lf 13282196226605860044900) (lf 882810542271004722) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162451) (lf 990900775847247908) (lf 3162451) (lf 3162451))) (node (node (lf 188431) (lf 8855247882485865283600) (lf 188431) (lf 188431)) (node (lf 12027736550504854511682) (lf 1135019268766662714) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2007157) (lf 990902975072010314) (lf 2007157) (lf 2007157)) (node (lf 13691543619) (lf 8117450199120411656248) (lf 13691543619) (lf 13691543619)))) (node (node (node (lf 1335443) (lf 107212853674012) (lf 1335443) (lf 1335443)) (node (lf 61026049810447) (lf 1135026961187029016) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426781003847) (lf 1004400582565707784) (lf 65426781003847) (lf 65426781003847)) (node (lf 8658067553) (lf 882796790993436684) (lf 8658067553) (lf 8658067553))) (node (node (lf 5301985295) (lf 981891933365026870) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 1134992876326617116) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892581) (lf 1098983322371915796) (lf 1892581) (lf 1892581)) (node (lf 3457327) (lf 8117450179329202356244) (lf 3457327) (lf 3457327))) (node (node (lf 31337759285257) (lf 1080983770423492698) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860085) (lf 819754096281436212) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980467917) (lf 1004411580903374904) (lf 16980467917) (lf 16980467917)) (node (lf 3318163) (lf 801731997163995174) (lf 3318163) (lf 3318163))) (node (node (lf 1826959) (lf 9298140877041540218896) (lf 1826959) (lf 1826959)) (node (lf 58829979639883) (lf 9298086860234290741312) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147479) (lf 747672307484426248) (lf 8121147479) (lf 8121147479)) (node (lf 878307490117713936) (lf 1099005860212703292) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 13221666949) (lf 10939531304) (lf 13221666949) (lf 13221666949)) (node (lf 32439284424723) (lf 1134992876326158364) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357895706) (lf 1044940126038065160) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293443) (lf 891820483057057804) (lf 3293443) (lf 3293443))) (node (node (lf 87970662170760) (lf 1135009371618508858) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653869361651925142) (lf 837769590141796392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 122610311200804) (lf 1876069) (lf 1876069)) (node (lf 3277117) (lf 4026875940) (lf 3277117) (lf 3277117))) (node (node (lf 14698111123) (lf 79167521751056) (lf 14698111123) (lf 14698111123)) (node (lf 1581247) (lf 112162266611764) (lf 1581247) (lf 1581247)) (node (lf 7449731119) (lf 134148203995196) (lf 7449731119) (lf 7449731119)) (node (lf 3408241) (lf 8117450189224807006246) (lf 3408241) (lf 3408241))) (node (node (lf 105563922071696) (lf 98959536488472) (lf 105563922071696) (lf 105563922071696)) (node (lf 14832738507) (lf 13690994774) (lf 14832738507) (lf 14832738507)) (node (lf 8255266907) (lf 909801896485879816) (lf 8255266907) (lf 8255266907)) (lf 1135014318145765392))) (node (node (node (lf 13356032135) (lf 112163273687086) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 9297978754052024352796) (lf 1482805) (lf 1482805)) (node (lf 1567320846287716380) (lf 107758515421196) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3195157) (lf 1044916484390027284) (lf 3195157) (lf 3195157))) (node (node (lf 14161240211) (lf 1135014321366990912) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023605) (lf 105561169854504) (lf 66524816023605) (lf 66524816023605)) (node (lf 6912794663) (lf 1099000915765919782) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 990893079265738788) (lf 3162439) (lf 3162439))) (node (node (lf 85837127537679366701088780) (lf 702640714760290320) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 614467) (lf 9298023804341949300790) (lf 614467) (lf 614467)) (node (lf 1990771) (lf 1044957722250641476) (lf 1990771) (lf 1990771)) (node (lf 3375485) (lf 1098986069003108394) (lf 3375485) (lf 3375485))) (node (node (lf 30239724216359) (lf 1080962874132037656) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998050958) (lf 113257751511118) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 14020102025499227619388) (lf 8117396129536604045320) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 13086933016)))) (node (node (node (node (lf 1106053) (lf 112161126055964) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 119860458373144) (lf 57728185999397) (lf 57728185999397)) (node (lf 16443400389) (lf 122608834625599) (lf 16443400389) (lf 16443400389)) (node (lf 2056439) (lf 4026826764) (lf 2056439) (lf 2056439))) (node (node (lf 9887580933094851559428) (lf 98966986031156) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64324987297813) (lf 1135019266753396764) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321697) (lf 105013293056020) (lf 6510321697) (lf 6510321697)) (node (lf 3326245) (lf 8117396136133673811988) (lf 3326245) (lf 3326245))) (node (node (lf 1677910035) (lf 119857706909782) (lf 1677910035) (lf 1677910035)) (node (lf 67623924949035) (lf 131949449314344) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925227) (lf 945860937054306354) (lf 1925227) (lf 1925227)) (node (lf 3342675) (lf 1044956066809085988) (lf 3342675) (lf 3342675))) (node (node (lf 1319067) (lf 918839886764048400) (lf 1319067) (lf 1319067)) (node (lf 15503843527) (lf 1135009369001033786) (lf 15503843527) (lf 15503843527)) (node (lf 66528306044981) (lf 1099000918181838922) (lf 66528306044981) (lf 66528306044981)) (node (lf 107212047581200) (lf 9003002001051137835064) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 872488965) (lf 107214061027368) (lf 872488965) (lf 872488965)) (node (lf 131403384938639) (lf 131949449314328) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672278) (lf 74773166522376) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8658034753) (lf 1098969576328445964) (lf 8658034753) (lf 8658034753))) (node (node (lf 11745222795) (lf 864793393975787578) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258007) (lf 837765192095219752) (lf 65424633258007) (lf 65424633258007)) (node (lf 1876131) (lf 14965620772) (lf 1876131) (lf 1876131)) (node (lf 3195187) (lf 91262283989028) (lf 3195187) (lf 3195187))) (node (node (lf 10330428896601853558792) (lf 131952334995552) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311901) (lf 8855274923874838855732) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980517069) (lf 1044940129259290680) (lf 16980517069) (lf 16980517069)) (node (lf 3490145) (lf 7305739406784581795878) (lf 3490145) (lf 3490145))) (node (node (lf 2214830097) (lf 9298239956233342550032) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519691862294538) (lf 105561170116672) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577781943) (lf 990866690986311688) (lf 16577781943) (lf 16577781943)) (node (lf 927848735286345744) (lf 8560280149878373056580) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 4764803079) (lf 10939727912) (lf 4764803079) (lf 4764803079)) (node (lf 92487031319405306755432466) (lf 6862999529118679597084) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956933029675210) (lf 105013292728332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 1098986069003108364) (lf 3211529) (lf 3211529))) (node (node (lf 3422724115) (lf 927847087293972544) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558581) (lf 864793387331960872) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852564549) (lf 122606686912550) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 120952453414948) (lf 3375425) (lf 3375425))) (node (node (lf 8043618171440365453450) (lf 927820693310210064) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 927840487338524724) (lf 1581121) (lf 1581121)) (node (lf 16040943823) (lf 1004411581708681284) (lf 16040943823) (lf 16040943823)) (node (lf 3195253) (lf 9003001991155533185062) (lf 3195253) (lf 3195253))) (node (node (lf 352291) (lf 13690535960) (lf 352291) (lf 352291)) (node (lf 5302214727) (lf 119860458422362) (lf 5302214727) (lf 5302214727)) (node (lf 16980599003) (lf 747672307753074696) (lf 16980599003) (lf 16980599003)) (lf 13086556184))) (node (node (node (lf 9740061023700435124228) (lf 981891932828155950) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 64325255864371) (lf 837755299040804892) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832853149) (lf 115461539381260) (lf 14832853149) (lf 14832853149)) (node (lf 3375385) (lf 747678906030800916) (lf 3375385) (lf 3375385))) (node (node (lf 15944596496403) (lf 13691805782) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953443865) (lf 13690994728) (lf 35737953443865) (lf 35737953443865)) (node (lf 15638257831) (lf 107764957872170) (lf 15638257831) (lf 15638257831)) (node (lf 3342663) (lf 108856349261860) (lf 3342663) (lf 3342663))) (node (node (lf 121506840682645) (lf 112159850037264) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663171) (lf 112162400632886) (lf 1663171) (lf 1663171)) (node (lf 8255332403) (lf 1004413780866187334) (lf 8255332403) (lf 8255332403)) (node (lf 3539325) (lf 9002839868166017318962) (lf 3539325) (lf 3539325))) (node (node (lf 88859811084653856798556166) (lf 1080963973643681816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510206993) (lf 119853210615894) (lf 6510206993) (lf 6510206993)) (node (lf 16980599029) (lf 990866690986704904) (lf 16980599029) (lf 16980599029)) (lf 131952334995480)))) (node (node (node (node (lf 1597573) (lf 107212853395484) (lf 1597573) (lf 1597573)) (node (lf 32438747488267) (lf 138552156323864) (lf 32438747488267) (lf 32438747488267)) (node (lf 1810581) (lf 127558314950719) (lf 1810581) (lf 1810581)) (node (lf 2023663) (lf 115454224138252) (lf 2023663) (lf 2023663))) (node (node (lf 1206980094371930116) (lf 98966986227764) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 134702591025301) (lf 8855364982673246896156) (lf 134702591025301) (lf 134702591025301)) (node (lf 942181) (lf 1004410478975811604) (lf 942181) (lf 942181)) (node (lf 3326247) (lf 891794094777925652) (lf 3326247) (lf 3326247))) (node (node (lf 3691175955) (lf 131952334995542) (lf 3691175955) (lf 3691175955)) (node (lf 104466155454618) (lf 9297969756748374245422) (lf 104466155454618) (lf 104466155454618)) (node (lf 8255266859) (lf 1044940128856637490) (lf 8255266859) (lf 8255266859)) (node (lf 3359067) (lf 91263491981350) (lf 3359067) (lf 3359067))) (node (node (lf 1826977) (lf 1080976070419546128) (lf 1826977) (lf 1826977)) (node (lf 13356277897) (lf 112163071639616) (lf 13356277897) (lf 13356277897)) (node (lf 13724936101522781798452) (lf 1098993770618060882) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 107212047712272) (lf 990899676335603772) (lf 107212047712272) (lf 107212047712272)))) (node (node (node (lf 1409392645) (lf 105564055535656) (lf 1409392645) (lf 1409392645)) (node (lf 1974447) (lf 864776894657396764) (lf 1974447) (lf 1974447)) (node (lf 67626206978131) (lf 1004410478170505224) (lf 67626206978131) (lf 67626206978131)) (node (lf 17249050817) (lf 101159096745996) (lf 17249050817) (lf 17249050817))) (node (node (lf 13892968591) (lf 107214866661434) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 819754091852234792) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892515) (lf 122607894986788) (lf 1892515) (lf 1892515)) (node (lf 3359031) (lf 882796790993436708) (lf 3359031) (lf 3359031))) (node (node (lf 3959660571) (lf 138549404860512) (lf 3959660571) (lf 3959660571)) (node (lf 11658900736126696767516) (lf 8855301945472603127860) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1876173) (lf 107758515421244) (lf 1876173) (lf 1876173)) (node (lf 3309923) (lf 882796790993616934) (lf 3309923) (lf 3309923))) (node (node (lf 4362346521) (lf 864776894657298456) (lf 4362346521) (lf 4362346521)) (node (lf 120410282221707) (lf 1135012667536113728) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528306077753) (lf 666607515668217864) (lf 66528306077753) (lf 66528306077753)) (node (lf 981891930814890000) (lf 9003056064037875679324) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 4765048839) (lf 878300895061114926) (lf 4765048839) (lf 4765048839)) (node (lf 102816485367955) (lf 810733700605444124) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956382669815962) (lf 14965571596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 801722100888141844) (lf 3326217) (lf 3326217))) (node (node (lf 5570256915) (lf 981891934036115520) (lf 5570256915) (lf 5570256915)) (node (lf 35737953558569) (lf 102262634922024) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443580645) (lf 1004403883113906214) (lf 16443580645) (lf 16443580645)) (node (lf 3522881) (lf 882803388063301668) (lf 3522881) (lf 3522881))) (node (node (lf 33537051025421) (lf 702640709391581200) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806492703664705601568) (lf 1080962874132398132) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040714415) (lf 1004413780731969604) (lf 16040714415) (lf 16040714415)) (node (lf 3375481) (lf 882806686598234154) (lf 3375481) (lf 3375481))) (node (node (lf 29139809902597) (lf 131948911853592) (lf 29139809902597) (lf 29139809902597)) (node (lf 43435743043599) (lf 131955086458976) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846250171) (lf 8117315064743311228936) (lf 16846250171) (lf 16846250171)) (lf 100066497314840))) (node (node (node (lf 79174032212100) (lf 95668451344430) (lf 79174032212100) (lf 79174032212100)) (node (lf 29140480991253) (lf 918839887569354780) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980353229) (lf 122610311200780) (lf 16980353229) (lf 16980353229)) (node (lf 3391773) (lf 9002758786880050085908) (lf 3391773) (lf 3391773))) (node (node (lf 10182836931263069331474) (lf 131955086876784) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 94300641436780481776877608) (lf 981897974504865832) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 16577781927) (lf 122610311200810) (lf 16577781927) (lf 16577781927)) (node (lf 3260747) (lf 127550328635428) (lf 3260747) (lf 3260747))) (node (node (lf 120957017759898) (lf 79172890591248) (lf 120957017759898) (lf 120957017759898)) (node (lf 178125514752004) (lf 864793389479493690) (lf 178125514752004) (lf 178125514752004)) (node (lf 16443662547) (lf 990900776048754758) (lf 16443662547) (lf 16443662547)) (node (lf 3441023) (lf 7748515314347014651954) (lf 3441023) (lf 3441023))) (node (node (lf 819750800901554310) (lf 1080966172666970136) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 184724396556304) (lf 119854821277786) (lf 184724396556304) (lf 184724396556304)) (node (lf 16980549853) (lf 9002893888271801679880) (lf 16980549853) (lf 16980549853)) (lf 89620666974236))))) (node (node (node (node (node (lf 155653) (lf 878300893853155356) (lf 155653) (lf 155653)) (node (lf 31338833174565) (lf 105558888153112) (lf 31338833174565) (lf 31338833174565)) (node (lf 12470512453668770955282) (lf 138546787582048) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 974959) (lf 747678904554258444) (lf 974959) (lf 974959))) (node (node (lf 2885804043) (lf 878304193998700596) (lf 2885804043) (lf 2885804043)) (node (lf 64325524332597) (lf 9298023790048298139676) (lf 64325524332597) (lf 64325524332597)) (node (lf 1826911) (lf 122605478903828) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 6789203541226405904404) (lf 3490079) (lf 3490079))) (node (node (lf 12147925139) (lf 981897981551394894) (lf 12147925139) (lf 12147925139)) (node (lf 12416630964) (lf 131948912230440) (lf 12416630964) (lf 12416630964)) (node (lf 66527500754985) (lf 1004403883919212594) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211601) (lf 990899676335603748) (lf 3211601) (lf 3211601))) (node (node (lf 221207) (lf 7600869285471334072336) (lf 221207) (lf 221207)) (node (lf 1876165) (lf 112162669068346) (lf 1876165) (lf 1876165)) (node (lf 16846315699) (lf 1099000917913403462) (lf 16846315699) (lf 16846315699)) (node (lf 107214463729699) (lf 1098979471933276216) (lf 107214463729699) (lf 107214463729699)))) (node (node (node (lf 1204363) (lf 1080953531236483100) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 8053768216) (lf 1433647) (lf 1433647)) (node (lf 16443482261) (lf 1004393985495842824) (lf 16443482261) (lf 16443482261)) (node (lf 2105473) (lf 801731996492808204) (lf 2105473) (lf 2105473))) (node (node (lf 5301723147) (lf 112162401181750) (lf 5301723147) (lf 5301723147)) (node (lf 134152566751380) (lf 981870488727535644) (lf 134152566751380) (lf 134152566751380)) (node (lf 942187) (lf 1004418175557320724) (lf 942187) (lf 942187)) (node (lf 3309867) (lf 1098959680723976212) (lf 3309867) (lf 3309867))) (node (node (lf 100065692762246) (lf 119857706958938) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738222026781) (lf 6863008549512073887796) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925323) (lf 122607895019576) (lf 1925323) (lf 1925323)) (node (lf 3539291) (lf 1044926379994726438) (lf 3539291) (lf 3539291))) (node (node (lf 1237135) (lf 9298086833846011674640) (lf 1237135) (lf 1237135)) (node (lf 1908873) (lf 1135019269169315904) (lf 1908873) (lf 1908873)) (node (lf 1135041812513980596) (lf 1099005867393450088) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 819744752043212816) (lf 1044946171204288572) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 4630814725) (lf 5771911208) (lf 4630814725) (lf 4630814725)) (node (lf 131954281660560) (lf 85768349745180) (lf 131954281660560) (lf 131954281660560)) (node (lf 50033349713947) (lf 1004418174752014344) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227907) (lf 1044936275599491084) (lf 3227907) (lf 3227907))) (node (node (lf 2214731789) (lf 1080966176089964602) (lf 2214731789) (lf 2214731789)) (node (lf 135801968418983) (lf 98962489376808) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990819) (lf 122608834625572) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 1098969576328445988) (lf 3359035) (lf 3359035))) (node (node (lf 12550643867) (lf 1135039060579942512) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 981896881033134132) (lf 516155) (lf 516155)) (node (lf 7584210991) (lf 122610311200828) (lf 7584210991) (lf 7584210991)) (node (lf 3391851) (lf 1044926379994873894) (lf 3391851) (lf 3391851))) (node (node (lf 10805813393) (lf 85769960259608) (lf 10805813393) (lf 10805813393)) (node (lf 8634058123378647646346) (lf 113263388852302) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2056315) (lf 828737101985251336) (lf 2056315) (lf 2056315)) (lf 89619862323216))) (node (node (node (lf 11208351879) (lf 864786796906020910) (lf 11208351879) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 9297969746852769595420) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725987057693) (lf 6375833612) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293453) (lf 909808493555646484) (lf 3293453) (lf 3293453))) (node (node (lf 12013723795) (lf 105564055994432) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136281) (lf 981890277923356712) (lf 66524279136281) (lf 66524279136281)) (node (lf 7986815079) (lf 1004418176765280294) (lf 7986815079) (lf 7986815079)) (node (lf 3260741) (lf 882806686598234148) (lf 3260741) (lf 3260741))) (node (node (lf 51129237020685) (lf 8043483056850111528976) (lf 51129237020685) (lf 51129237020685)) (node (lf 1597507) (lf 1135006070466347060) (lf 1597507) (lf 1597507)) (node (lf 1974511) (lf 990899676537126980) (lf 1974511) (lf 1974511)) (node (lf 3539321) (lf 120952453562410) (lf 3539321) (lf 3539321))) (node (node (lf 88255274414891845003001860) (lf 864790088797028376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 131405532717199) (lf 138552156323960) (lf 131405532717199) (lf 131405532717199)) (node (lf 70926889361469) (lf 8560090965708674318344) (lf 70926889361469) (lf 70926889361469)) (lf 13691805720)))) (node (node (node (node (lf 155659) (lf 878304192388087836) (lf 155659) (lf 155659)) (node (lf 57728185999399) (lf 1135012667535654936) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728709) (lf 122606687084582) (lf 1728709) (lf 1728709)) (node (lf 2105591) (lf 2818867212) (lf 2105591) (lf 2105591))) (node (node (lf 13624369291) (lf 927848737702264884) (lf 13624369291) (lf 13624369291)) (node (lf 33538661720085) (lf 112160655802396) (lf 33538661720085) (lf 33538661720085)) (node (lf 778319) (lf 1004400583371014164) (lf 778319) (lf 778319)) (node (lf 3227941) (lf 9002812830075578630164) (lf 3227941) (lf 3227941))) (node (node (lf 12147925125) (lf 113262784872526) (lf 12147925125) (lf 12147925125)) (node (lf 33539064487979) (lf 131948912312360) (lf 33539064487979) (lf 33539064487979)) (node (lf 13282160193960349040680) (lf 1004410480989077554) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195219) (lf 1044946171204288548) (lf 3195219) (lf 3195219))) (node (node (lf 516119) (lf 810727105817378832) (lf 516119) (lf 516119)) (node (lf 12027664488512300269574) (lf 927843784262795322) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727597867123) (lf 1004423676739420234) (lf 68727597867123) (lf 68727597867123)) (node (lf 119859854393379) (lf 8560172056890246201400) (lf 119859854393379) (lf 119859854393379)))) (node (node (node (lf 1597587) (lf 1134996726765027356) (lf 1597587) (lf 1597587)) (node (lf 11142328850567594819598) (lf 131948912312344) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 47834326425623) (lf 860288693024784392) (lf 47834326425623) (lf 47834326425623)) (node (lf 8658067521) (lf 909818389160312844) (lf 8658067521) (lf 8658067521))) (node (node (lf 9731956875) (lf 100066497658934) (lf 9731956875) (lf 9731956875)) (node (lf 31339772698647) (lf 1080949680529866780) (lf 31339772698647) (lf 31339772698647)) (node (lf 1925349) (lf 1098959680724262932) (lf 1925349) (lf 1925349)) (node (lf 3506479) (lf 8560172037099036901396) (lf 3506479) (lf 3506479))) (node (node (lf 84626873552489231146975240) (lf 119859854639194) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570860061) (lf 9297978767246163886132) (lf 68723570860061) (lf 68723570860061)) (node (lf 2072811) (lf 909832140437930040) (lf 2072811) (lf 2072811)) (node (lf 3375457) (lf 7453286337776762372134) (lf 3375457) (lf 3375457))) (node (node (lf 8191210140627507527822) (lf 79172891050000) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081278475) (lf 105559559422016) (lf 50033081278475) (lf 50033081278475)) (node (lf 8121147447) (lf 828737101985054728) (lf 8121147447) (lf 8121147447)) (node (lf 112161125957648) (lf 9002902928456405270596) (lf 112161125957648) (lf 112161125957648)))) (node (node (node (lf 107762072748165) (lf 13087014952) (lf 107762072748165) (lf 107762072748165)) (node (lf 92484965266054652776169490) (lf 6641611578635998052380) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 104576584825607806998102042) (lf 1044957718224109576) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3318163) (lf 909834881834975244) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 1135014320964337722) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 864791188308672552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852597349) (lf 127556167467044) (lf 7852597349) (lf 7852597349)) (node (lf 3309885) (lf 107756703268900) (lf 3309885) (lf 3309885))) (node (node (lf 12550627467) (lf 810727101253746704) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 1135019268364009524) (lf 1564859) (lf 1564859)) (node (lf 16175194347) (lf 134155384815676) (lf 16175194347) (lf 16175194347)) (node (lf 3441009) (lf 8560172046994641551398) (lf 3441009) (lf 3441009))) (node (node (lf 1335331) (lf 100059182333976) (lf 1335331) (lf 1335331)) (node (lf 14832738501) (lf 131955086458966) (lf 14832738501) (lf 14832738501)) (node (lf 8255135803) (lf 990866690986508296) (lf 8255135803) (lf 8255135803)) (lf 89620666875928))) (node (node (node (lf 7305658333200028598407) (lf 927848737299611694) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538930286643) (lf 7084387479601361141788) (lf 33538930286643) (lf 33538930286643)) (node (lf 1567320846489067548) (lf 122608700391436) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3277077) (lf 1098959680723779604) (lf 3277077) (lf 3277077))) (node (node (lf 14161436819) (lf 113263389204558) (lf 14161436819) (lf 14161436819)) (node (lf 31339638497305) (lf 1135012667535654952) (lf 31339638497305) (lf 31339638497305)) (node (lf 16040927463) (lf 105015708942378) (lf 16040927463) (lf 16040927463)) (node (lf 3211591) (lf 1044936275599491108) (lf 3211591) (lf 3211591))) (node (node (lf 85837127663781805736280084) (lf 810727101253877776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 927853685638807606) (lf 680003) (lf 680003)) (node (lf 7852679251) (lf 1098986074036666436) (lf 7852679251) (lf 7852679251)) (node (lf 3391869) (lf 1099005860212703274) (lf 3391869) (lf 3391869))) (node (node (lf 25841275035655) (lf 98964099989528) (lf 25841275035655) (lf 25841275035655)) (node (lf 1071978770998018190) (lf 1135020364117311566) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 114852675792889672658288700) (lf 8560117987306438590472) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 119859854393368)))) (node (node (node (node (lf 1138821) (lf 112163273539612) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 13690994712) (lf 57727112224777) (lf 57727112224777)) (node (lf 14161584277) (lf 122609103093823) (lf 14161584277) (lf 14161584277)) (node (lf 2056431) (lf 107756703219724) (lf 2056431) (lf 2056431))) (node (node (lf 1206973497100812292) (lf 107214464090164) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 101716973740181) (lf 927827290917290012) (lf 101716973740181) (lf 101716973740181)) (node (lf 12987084341976450695200) (lf 122605479100436) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162407) (lf 8560117993903508357140) (lf 3162407) (lf 3162407))) (node (node (lf 1677910023) (lf 119859854393430) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550665754) (lf 1135039055815114792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449960523) (lf 1004418177570586674) (lf 7449960523) (lf 7449960523)) (node (lf 3359063) (lf 1098999263142838308) (lf 3359063) (lf 3359063))) (node (node (lf 1319063) (lf 864770301345923088) (lf 1319063) (lf 1319063)) (node (lf 13893165191) (lf 9298239979323086733370) (lf 13893165191) (lf 13893165191)) (node (lf 13724936103172250681444) (lf 990907373118521426) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 734172510832263184) (lf 891820483057057852) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 1409359877) (lf 107214463729704) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664227982) (lf 1135039055815114776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248573974) (lf 122604673794056) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8657969249) (lf 101158828195852) (lf 8657969249) (lf 8657969249))) (node (node (lf 13892706443) (lf 878307492936286266) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 864786790262095912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925351) (lf 105015306240036) (lf 1925351) (lf 1925351)) (node (lf 3227955) (lf 801731996492808228) (lf 3227955) (lf 3227955))) (node (node (lf 10330428900450345598984) (lf 131954482479200) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570810909) (lf 9297996781644673400884) (lf 68723570810909) (lf 68723570810909)) (node (lf 2072817) (lf 1098983324787834936) (lf 2072817) (lf 2072817)) (node (lf 3514795) (lf 7748461264554416341030) (lf 3514795) (lf 3514795))) (node (node (lf 4362346525) (lf 85764591550488) (lf 4362346525) (lf 4362346525)) (node (lf 120410416455883) (lf 1135012667535917120) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805928259766) (lf 1044909887320064008) (lf 135805928259766) (lf 135805928259766)) (node (lf 89619862044688) (lf 9003002007648207601732) (lf 89619862044688) (lf 89619862044688)))) (node (node (node (lf 2617368583) (lf 13087211560) (lf 2617368583) (lf 2617368583)) (node (lf 102816619602099) (lf 7084360458003596869660) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191345281055680184474) (lf 81370235961356) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3227913) (lf 1099005860212703244) (lf 3227913) (lf 3227913))) (node (node (lf 5570207763) (lf 927848738507571264) (lf 5570207763) (lf 5570207763)) (node (lf 31339772813353) (lf 112162668757032) (lf 31339772813353) (lf 31339772813353)) (node (lf 7852564517) (lf 801731999512805414) (lf 7852564517) (lf 7852564517)) (node (lf 3408193) (lf 127550328487972) (lf 3408193) (lf 3408193))) (node (node (lf 1286173) (lf 79171279847440) (lf 1286173) (lf 1286173)) (node (lf 70922862567481) (lf 98962489655348) (lf 70922862567481) (lf 70922862567481)) (node (lf 16040943791) (lf 909834881834975295) (lf 16040943791) (lf 16040943791)) (node (lf 3277173) (lf 828760191729549354) (lf 3277173) (lf 3277173))) (node (node (lf 417827) (lf 113254932480024) (lf 417827) (lf 417827)) (node (lf 7449731143) (lf 1080983771027472474) (lf 7449731143) (lf 7449731143)) (node (lf 16980598971) (lf 6789149491433807593480) (lf 16980598971) (lf 16980598971)) (lf 95668450738200))) (node (node (node (lf 9740061028098481635332) (lf 95668451147822) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538661834789) (lf 8855274910680699322396) (lf 33538661834789) (lf 33538661834789)) (node (lf 139103053766861) (lf 115455096930316) (lf 139103053766861) (lf 139103053766861)) (node (lf 3424537) (lf 7231871355800711905300) (lf 3424537) (lf 3424537))) (node (node (lf 15944596496389) (lf 119860459233370) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524816023593) (lf 131955086458920) (lf 66524816023593) (lf 66524816023593)) (node (lf 16040911047) (lf 122608700391466) (lf 16040911047) (lf 16040911047)) (node (lf 3162443) (lf 111055640952868) (lf 3162443) (lf 3162443))) (node (node (lf 87971467575444) (lf 927820693310341136) (lf 87971467575444) (lf 87971467575444)) (node (lf 1728707) (lf 1135007169977696310) (lf 1728707) (lf 1728707)) (node (lf 7718199347) (lf 945864786217418822) (lf 7718199347) (lf 7718199347)) (node (lf 3359103) (lf 882803388063383602) (lf 3359103) (lf 3359103))) (node (node (lf 88859811120682653817520134) (lf 100063611633688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7583948817) (lf 8053850198) (lf 7583948817) (lf 7583948817)) (node (lf 16980599005) (lf 1044909887320457224) (lf 16980599005) (lf 16980599005)) (lf 131954482479128)))) (node (node (node (node (lf 1138823) (lf 981874339434151964) (lf 1138823) (lf 1138823)) (node (lf 58827831894059) (lf 113256140750872) (lf 58827831894059) (lf 58827831894059)) (node (lf 2007237) (lf 122604673400840) (lf 2007237) (lf 2007237)) (node (lf 2023647) (lf 120952453365772) (lf 2023647) (lf 2023647))) (node (node (lf 1171471) (lf 107214464286772) (lf 1171471) (lf 1171471)) (node (lf 101167217918100) (lf 85768350122012) (lf 101167217918100) (lf 101167217918100)) (node (lf 876647) (lf 1004411578487455764) (lf 876647) (lf 876647)) (node (lf 3424553) (lf 909808493555843092) (lf 3424553) (lf 3424553))) (node (node (lf 5838659603) (lf 131954482479190) (lf 5838659603) (lf 5838659603)) (node (lf 137451705688242) (lf 918836590242381870) (lf 137451705688242) (lf 137451705688242)) (node (lf 7181262891) (lf 1044957721042681906) (lf 7181262891) (lf 7181262891)) (node (lf 3391835) (lf 882796790993469478) (lf 3391835) (lf 3391835))) (node (node (lf 1269911) (lf 112159850692624) (lf 1269911) (lf 1269911)) (node (lf 1908935) (lf 981896881838440512) (lf 1908935) (lf 1908935)) (node (lf 16980549875) (lf 1099000918718709842) (lf 16980549875) (lf 16980549875)) (node (lf 783715955024183312) (lf 1044942872669356092) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 2483134469) (lf 107215269134376) (lf 2483134469) (lf 2483134469)) (node (lf 16174669969) (lf 112160655343644) (lf 16174669969) (lf 16174669969)) (node (lf 51133398278171) (lf 891817738707189768) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304157569216) (lf 882806686598234124) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1187857) (lf 981886984287633466) (lf 1187857) (lf 1187857)) (node (lf 135802102669491) (lf 837768490630152232) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990891) (lf 12818284580) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 909818389160312868) (lf 3424567) (lf 3424567))) (node (node (lf 6107144219) (lf 138551552344160) (lf 6107144219) (lf 6107144219)) (node (lf 11658900734477227950108) (lf 864790092555223092) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 2072781) (lf 122608700391484) (lf 2072781) (lf 2072781)) (node (lf 3178857) (lf 891803990382575654) (lf 3178857) (lf 3178857))) (node (node (lf 6509830169) (lf 112160655245336) (lf 6509830169) (lf 6509830169)) (node (lf 120410416439435) (lf 113263388573774) (lf 120410416439435) (lf 120410416439435)) (node (lf 13872528070710259515448) (lf 8117233999950018412552) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 89619862126608))) (node (node (node (lf 9597689991) (lf 819750800632234030) (lf 9597689991) (lf 9597689991)) (node (lf 133603213615283) (lf 8043591149838238384156) (lf 133603213615283) (lf 133603213615283)) (node (lf 1810525) (lf 122606686879756) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 828743699055018004) (lf 3178765) (lf 3178765))) (node (node (lf 5570453523) (lf 105564055797824) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558553) (lf 1135009369000722472) (lf 35737953558553) (lf 35737953558553)) (node (lf 2007269) (lf 122606687060006) (lf 2007269) (lf 2007269)) (node (lf 3547567) (lf 990889780730806308) (lf 3547567) (lf 3547567))) (node (node (lf 51129505521685) (lf 6641530507245635469328) (lf 51129505521685) (lf 51129505521685)) (node (lf 11806492703664705568800) (lf 98964100350004) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8855513644349823500462) (lf 945863686705791044) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408249) (lf 891813885987192874) (lf 3408249) (lf 3408249))) (node (node (lf 55528894308389) (lf 8053391384) (lf 55528894308389) (lf 55528894308389)) (node (lf 61028197556239) (lf 13691191392) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846119099) (lf 8560036922513145774088) (lf 16846119099) (lf 16846119099)) (lf 107214866432024))) (node (node (node (lf 1138699) (lf 107214061633582) (lf 1138699) (lf 1138699)) (node (lf 64324987412517) (lf 7600923335263932383260) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832738461) (lf 127558314950668) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 828743699055067156) (lf 3490077) (lf 3490077))) (node (node (lf 10182836929063844724740) (lf 13691543672) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115288719541) (lf 113256140750888) (lf 106115288719541) (lf 106115288719541)) (node (lf 15503777959) (lf 127556167467050) (lf 15503777959) (lf 15503777959)) (node (lf 3293515) (lf 134148203708452) (lf 3293515) (lf 3293515))) (node (node (lf 120956816408724) (lf 1134986279256391696) (lf 120956816408724) (lf 120956816408724)) (node (lf 1459221259480481796) (lf 8855301948771138011194) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443662515) (lf 1004423676470984774) (lf 16443662515) (lf 16443662515)) (node (lf 3473791) (lf 8560172053591711318066) (lf 3473791) (lf 3473791))) (node (node (lf 1035927981531652258) (lf 102262634922008) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728595) (lf 9298239996915272777818) (lf 1728595) (lf 1728595)) (node (lf 1153060609606975708) (lf 8560280116893024223240) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 107212853018652))))) (node (node (node (node (node (lf 286725) (lf 819744752848519196) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 105559559241752) (lf 22542605918217) (lf 22542605918217)) (node (lf 16309248211) (lf 12818571276) (lf 16309248211) (lf 16309248211)) (node (lf 974943) (lf 828743699054886924) (lf 974943) (lf 974943))) (node (node (lf 5033287691) (lf 864790095440904244) (lf 5033287691) (lf 5033287691)) (node (lf 31339638464533) (lf 927853683893977116) (lf 31339638464533) (lf 31339638464533)) (node (lf 794719) (lf 1004393986301149204) (lf 794719) (lf 794719)) (node (lf 3522847) (lf 801722101559345172) (lf 3522847) (lf 3522847))) (node (node (lf 99516339626117) (lf 113260637192270) (lf 99516339626117) (lf 99516339626117)) (node (lf 12886417590) (lf 8053768232) (lf 12886417590) (lf 12886417590)) (node (lf 62129454227497) (lf 105015306321970) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244369) (lf 1044942872669356068) (lf 3244369) (lf 3244369))) (node (node (lf 221199) (lf 810727103535677456) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 1080976073238118458) (lf 1630279) (lf 1630279)) (node (lf 16309182643) (lf 945866978798223434) (lf 16309182643) (lf 16309182643)) (node (lf 105564055560256) (lf 7305793459875714990136) (lf 105564055560256) (lf 105564055560256)))) (node (node (node (lf 1335435) (lf 1080971123422527516) (lf 1335435) (lf 1335435)) (node (lf 25841409253391) (lf 119853210615832) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443285653) (lf 105012487602184) (lf 16443285653) (lf 16443285653)) (node (lf 8658067577) (lf 828753594659684364) (lf 8658067577) (lf 8658067577))) (node (node (lf 3154239495) (lf 107214598225974) (lf 3154239495) (lf 3154239495)) (node (lf 134152768102548) (lf 1080949679992864796) (lf 134152768102548) (lf 134152768102548)) (node (lf 876579) (lf 1004423673115541524) (lf 876579) (lf 876579)) (node (lf 3359023) (lf 7305793440084505690132) (lf 3359023) (lf 3359023))) (node (node (lf 13745439023113) (lf 119859854442586) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311931) (lf 7084369478396991160372) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040943819) (lf 882810542673657912) (lf 16040943819) (lf 16040943819)) (node (lf 3244381) (lf 1098969576328478758) (lf 3244381) (lf 3244381))) (node (node (lf 1826967) (lf 79171280355344) (lf 1826967) (lf 1826967)) (node (lf 127556637982856) (lf 927847082797678656) (lf 127556637982856) (lf 127556637982856)) (node (lf 2023543) (lf 666607512983797768) (lf 2023543) (lf 2023543)) (node (lf 837759150552727568) (lf 1044950569250865212) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 10000343173) (lf 119857706909736) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 1080949679992406044) (lf 1466419) (lf 1466419)) (node (lf 67626072694811) (lf 990866691188293640) (lf 67626072694811) (lf 67626072694811)) (node (lf 3260675) (lf 107756703416332) (lf 3260675) (lf 3260675))) (node (node (lf 9731956873) (lf 1080971125435793466) (lf 9731956873) (lf 9731956873)) (node (lf 7010591510958326464662) (lf 1080962874132037672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1597603) (lf 122609103093796) (lf 1597603) (lf 1597603)) (node (lf 3391803) (lf 97859890659364) (lf 3391803) (lf 3391803))) (node (node (lf 14698127515) (lf 138549404860536) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 112162266415156) (lf 516151) (lf 516151)) (node (lf 7449960527) (lf 127556167467068) (lf 7449960527) (lf 7449960527)) (node (lf 3285391) (lf 1098969576328626214) (lf 3285391) (lf 3285391))) (node (node (lf 12953329821) (lf 1134992876326060056) (lf 12953329821) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 1135020369486250062) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389615707) (lf 74770817515528) (lf 8389615707) (lf 8389615707)) (lf 107212048367632))) (node (node (node (lf 13355835527) (lf 878307492130979886) (lf 13355835527) (lf 13355835527)) (node (lf 8929061900174174208146) (lf 7084369465202851627036) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1567320846489067610) (lf 14965768204) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3326221) (lf 945837291111481364) (lf 3326221) (lf 3326221))) (node (node (lf 14161207443) (lf 107215269593152) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542185) (lf 105559559241768) (lf 35737953542185) (lf 35737953542185)) (node (lf 7047274567) (lf 1004423674323501094) (lf 7047274567) (lf 7047274567)) (node (lf 3293509) (lf 891813885987192868) (lf 3293509) (lf 3293509))) (node (node (lf 51131384569877) (lf 702640713149677584) (lf 51131384569877) (lf 51131384569877)) (node (lf 565315) (lf 864791189785149494) (lf 565315) (lf 565315)) (node (lf 1974505) (lf 1004423676336767044) (lf 1974505) (lf 1974505)) (node (lf 3187075) (lf 127550328635434) (lf 3187075) (lf 3187075))) (node (node (lf 10773348927598900822020) (lf 112162266054680) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1071978770998051014) (lf 113256140816462) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727329235005) (lf 828737102253850632) (lf 68727329235005) (lf 68727329235005)) (lf 113262784528408)))) (node (node (node (node (lf 286739) (lf 864780749122306076) (lf 286739) (lf 286739)) (node (lf 57727112241161) (lf 113263388508184) (lf 57727112241161) (lf 57727112241161)) (node (lf 2007251) (lf 122608700391487) (lf 2007251) (lf 2007251)) (node (lf 2105583) (lf 97859890610188) (lf 2105583) (lf 2105583))) (node (node (lf 111061010333835) (lf 107214464008244) (lf 111061010333835) (lf 111061010333835)) (node (lf 64325524299813) (lf 1080976071224852508) (lf 64325524299813) (lf 64325524299813)) (node (lf 1827035) (lf 1004403881905946644) (lf 1827035) (lf 1827035)) (node (lf 3260709) (lf 828743699323617300) (lf 3260709) (lf 3260709))) (node (node (lf 810733704834072708) (lf 1135020366734786638) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064422427) (lf 8053850152) (lf 33539064422427) (lf 33539064422427)) (node (lf 13282196222757368004648) (lf 1004411580500721714) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227987) (lf 990907372917112868) (lf 3227987) (lf 3227987))) (node (node (lf 778263) (lf 819734303461523472) (lf 778263) (lf 778263)) (node (lf 12027736546106338197510) (lf 8855419042361449857082) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727597867109) (lf 1044946177043005514) (lf 68727597867109) (lf 68727597867109)) (node (lf 13087014947) (lf 9002893914660080746552) (lf 13087014947) (lf 13087014947)))) (node (node (node (lf 7158066364012550996100) (lf 1135014318951071772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745419407) (lf 8053850136) (lf 11745419407) (lf 11745419407)) (node (lf 12618104422856248672326) (lf 1004403881100640264) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8658034801) (lf 990883183660941324) (lf 8658034801) (lf 8658034801))) (node (node (lf 9731956871) (lf 1080963977066709046) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508519) (lf 9298239962830412316700) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990885) (lf 1099000914557960212) (lf 1990885) (lf 1990885)) (node (lf 3522863) (lf 9002902902068126203924) (lf 3522863) (lf 3522863))) (node (node (lf 10330320810210796666888) (lf 1135026963804553306) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35738221977629) (lf 7084387492795500675124) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925325) (lf 1004413779926663224) (lf 1925325) (lf 1925325)) (node (lf 3408225) (lf 828753594928267302) (lf 3408225) (lf 3408225))) (node (node (lf 1318945) (lf 1134986279256850448) (lf 1318945) (lf 1318945)) (node (lf 12175256455500754599946) (lf 105561170034752) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986667575) (lf 74770817318920) (lf 7986667575) (lf 7986667575)) (node (lf 112163273441296) (lf 8560199085085080240196) (lf 112163273441296) (lf 112163273441296)))) (node (node (node (lf 1105927) (lf 131952334995496) (lf 1105927) (lf 1105927)) (node (lf 92487031319406406334308386) (lf 7600842270470639566876) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 138003542139083) (lf 1098953083654496264) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326211) (lf 990899676335603724) (lf 3326211) (lf 3326211))) (node (node (lf 1543675923) (lf 112163072270400) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 100062001020968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047258181) (lf 134148203995172) (lf 7047258181) (lf 7047258181)) (node (lf 3326269) (lf 108856349114404) (lf 3326269) (lf 3326269))) (node (node (lf 14698111115) (lf 819734300642705424) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 927840485727911988) (lf 1564855) (lf 1564855)) (node (lf 16175194343) (lf 891820491177246788) (lf 16175194343) (lf 16175194343)) (node (lf 3482023) (lf 9002893904764476096550) (lf 3482023) (lf 3482023))) (node (node (lf 303139) (lf 102258474024984) (lf 303139) (lf 303139)) (node (lf 120960038027460) (lf 13691191382) (lf 120960038027460) (lf 120960038027460)) (node (lf 16980599027) (lf 1044909887320260616) (lf 16980599027) (lf 16980599027)) (lf 107212852920344))) (node (node (node (lf 1122313) (lf 107214061355054) (lf 1122313) (lf 1122313)) (node (lf 31339638579237) (lf 918836589034422300) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832853197) (lf 108858027065356) (lf 14832853197) (lf 14832853197)) (node (lf 3293461) (lf 6567788569145960087572) (lf 3293461) (lf 3293461))) (node (node (lf 7748434236364146507923) (lf 113263389466702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119913) (lf 113263388508200) (lf 66524279119913) (lf 66524279119913)) (node (lf 16577798375) (lf 6375833642) (lf 16577798375) (lf 16577798375)) (node (lf 3260743) (lf 1098979471933243428) (lf 3260743) (lf 3260743))) (node (node (lf 85837127663781805736280076) (lf 837748699420753936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 112162400550966) (lf 1614019) (lf 1614019)) (node (lf 7852679219) (lf 1098986069003329604) (lf 7852679219) (lf 7852679219)) (node (lf 3416479) (lf 828760191998033970) (lf 3416479) (lf 3416479))) (node (node (lf 30239724199943) (lf 1135006070465789976) (lf 30239724199943) (lf 30239724199943)) (node (lf 8781650092016033906830) (lf 1080977168320561230) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 14020102025499227422780) (lf 882780298319200264) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 10939531288)))) (node (node (node (node (lf 1204357) (lf 927848736091652124) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 131955086458904) (lf 57728185999369) (lf 57728185999369)) (node (lf 1810629) (lf 122609640030271) (lf 1810629) (lf 1810629)) (node (lf 2056415) (lf 108856349065228) (lf 2056415) (lf 2056415))) (node (node (lf 1206980094371930122) (lf 1080962877555081268) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 134702591025331) (lf 8043708243428550230044) (lf 134702591025331) (lf 134702591025331)) (node (lf 843877) (lf 882810540257738772) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 9002839851673342902292) (lf 3211559) (lf 3211559))) (node (node (lf 3691192343) (lf 10939531350) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 138546787581992) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449960491) (lf 990896933328093234) (lf 7449960491) (lf 7449960491)) (node (lf 3424599) (lf 1099005860212703268) (lf 3424599) (lf 3424599))) (node (node (lf 1319055) (lf 927853683088670736) (lf 1319055) (lf 1319055)) (node (lf 1035941177349128326) (lf 1135009369001230394) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 112434676557187077582389300) (lf 1004423677276291154) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 878287698908119056) (lf 909834881834975292) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 2483101701) (lf 102265520603176) (lf 2483101701) (lf 2483101701)) (node (lf 1581231) (lf 810733698323644444) (lf 1581231) (lf 1581231)) (node (lf 1794139) (lf 882810539452432392) (lf 1794139) (lf 1794139)) (node (lf 8657969217) (lf 107756703268876) (lf 8657969217) (lf 8657969217))) (node (node (lf 11745222791) (lf 112162669617210) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 95663954444328) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990887) (lf 122607492284452) (lf 1990887) (lf 1990887)) (node (lf 3277107) (lf 828753594659684388) (lf 3277107) (lf 3277107))) (node (node (lf 10330428900450345582600) (lf 10939727968) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11658630518499585720348) (lf 918839889179967540) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1974477) (lf 1099000916973879352) (lf 1974477) (lf 1974477)) (node (lf 3539297) (lf 8117396146029278461990) (lf 3539297) (lf 3539297))) (node (node (lf 6509830173) (lf 810733698323546136) (lf 6509830173) (lf 6509830173)) (node (lf 129206509478091) (lf 1080969471739166784) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528440393833) (lf 666607514057605128) (lf 66528440393833) (lf 66528440393833)) (node (lf 107212048089104) (lf 9003056050843736145988) (lf 107212048089104) (lf 107212048089104)))) (node (node (node (lf 4764852231) (lf 138549404860456) (lf 4764852231) (lf 4764852231)) (node (lf 100617462112403) (lf 918833290499489820) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956933029675162) (lf 122605478772748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260681) (lf 747678904554389524) (lf 3260681) (lf 3260681))) (node (node (lf 5570224147) (lf 107215269314624) (lf 5570224147) (lf 5570224147)) (node (lf 31339772813337) (lf 102261024309288) (lf 31339772813337) (lf 31339772813337)) (node (lf 6778560549) (lf 1004400584578973734) (lf 6778560549) (lf 6778560549)) (node (lf 3440961) (lf 828760191729549348) (lf 3440961) (lf 3440961))) (node (node (lf 33537051025429) (lf 1080943082922508304) (lf 33537051025429) (lf 33537051025429)) (node (lf 11806492703664705601592) (lf 1080962874132316212) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911055) (lf 909834889686761540) (lf 16040911055) (lf 16040911055)) (node (lf 3309941) (lf 97860561813546) (lf 3309941) (lf 3309941))) (node (node (lf 1368227) (lf 5771690008) (lf 1368227) (lf 1368227)) (node (lf 5302181903) (lf 119860458618970) (lf 5302181903) (lf 5302181903)) (node (lf 16846315739) (lf 747672308961034248) (lf 16846315739) (lf 16846315739)) (lf 107214061027352))) (node (node (node (lf 9731907719) (lf 107214061436974) (lf 9731907719) (lf 9731907719)) (node (lf 33538661834773) (lf 837755300651417628) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733389981) (lf 122609640030220) (lf 121510733389981) (lf 121510733389981)) (node (lf 3490073) (lf 8117315071340380995604) (lf 3490073) (lf 3490073))) (node (node (lf 29139004497941) (lf 13691543648) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023577) (lf 13691191336) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040911015) (lf 122608834625578) (lf 16040911015) (lf 16040911015)) (node (lf 3195211) (lf 115454224334884) (lf 3195211) (lf 3195211))) (node (node (lf 990879889489084564) (lf 79171279978512) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613893) (lf 918839889582620730) (lf 1613893) (lf 1613893)) (node (lf 16577896691) (lf 1004418178912763974) (lf 16577896691) (lf 16577896691)) (node (lf 3383707) (lf 1044932977064640562) (lf 3383707) (lf 3383707))) (node (node (lf 88859811120685952352403462) (lf 864793387331960856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7584096273) (lf 138546787385430) (lf 7584096273) (lf 7584096273)) (node (lf 17249050869) (lf 1098953083654209544) (lf 17249050869) (lf 17249050869)) (lf 13087211544)))) (node (node (node (node (lf 1204359) (lf 981891931620196380) (lf 1204359) (lf 1204359)) (node (lf 10994520702000933650442) (lf 113257751363608) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1613973) (lf 1004384089891045384) (lf 1613973) (lf 1613973)) (node (lf 1958111) (lf 127550328438796) (lf 1958111) (lf 1958111))) (node (node (lf 1140973575) (lf 1135006073083625524) (lf 1140973575) (lf 1140973575)) (node (lf 134152768102578) (lf 1080949679992782876) (lf 134152768102578) (lf 134152768102578)) (node (lf 942183) (lf 909808494965243924) (lf 942183) (lf 942183)) (node (lf 3162411) (lf 945837291111677972) (lf 3162411) (lf 3162411))) (node (node (lf 5838921751) (lf 13087211606) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078618) (lf 864786794020339758) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13355992209000575352874) (lf 1098983324385181746) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3440987) (lf 909818389160345638) (lf 3440987) (lf 3440987))) (node (node (lf 1269903) (lf 1135019265948090384) (lf 1269903) (lf 1269903)) (node (lf 1630345) (lf 112163071721536) (lf 1630345) (lf 1630345)) (node (lf 139104664576181) (lf 1044957723861254236) (lf 139104664576181) (lf 139104664576181)) (node (lf 878297594512916496) (lf 1098986069003108412) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 4630618117) (lf 13691543592) (lf 4630618117) (lf 4630618117)) (node (lf 1581201) (lf 927827290380107804) (lf 1581201) (lf 1581201)) (node (lf 67626206978123) (lf 1004411577682149384) (lf 67626206978123) (lf 67626206978123)) (node (lf 3162371) (lf 891813885987192844) (lf 3162371) (lf 3162371))) (node (node (lf 9346855575561) (lf 981891933633462330) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107859607) (lf 864790088797028392) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925315) (lf 14965768228) (lf 1925315) (lf 1925315)) (node (lf 3506487) (lf 945847186716147748) (lf 3506487) (lf 3506487))) (node (node (lf 6107389979) (lf 131952335061104) (lf 6107389979) (lf 6107389979)) (node (lf 11658900736126696718364) (lf 9298023803242437673012) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1135039063198040268) (lf 108858027065404) (lf 1135039063198040268) (lf 1135039063198040268)) (node (lf 3211625) (lf 909818389160493094) (lf 3211625) (lf 3211625))) (node (node (lf 4362346513) (lf 981870486713761816) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478226456770) (lf 981897982155374670) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13872496543863466164280) (lf 8559955857719852957704) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 107212048171024))) (node (node (node (lf 10134560903) (lf 878301994572759086) (lf 10134560903) (lf 10134560903)) (node (lf 133603213631667) (lf 810733701276532764) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057755) (lf 122607492284428) (lf 68725987057755) (lf 68725987057755)) (node (lf 3195149) (lf 81367887282196) (lf 3195149) (lf 3195149))) (node (node (lf 10134659219) (lf 107215269396544) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 112163071459368) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876165) (lf 1004410480183771174) (lf 1876165) (lf 1876165)) (node (lf 3178821) (lf 1044932977064558628) (lf 3178821) (lf 3178821))) (node (node (lf 33537319477261) (lf 6862891436130552741904) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526433) (lf 1135006070466150452) (lf 12953526433) (lf 12953526433)) (node (lf 1974385) (lf 945863680263340100) (lf 1974385) (lf 1974385)) (node (lf 3424633) (lf 1044936275599491114) (lf 3424633) (lf 3424633))) (node (node (lf 10773132748219717271556) (lf 138546786926616) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 100949364644899552838074382) (lf 138552156323936) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298289549712696230074) (lf 9002758780282980319240) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 105564055535640))) (node (node (node (lf 1812045835) (lf 1135002774548742190) (lf 1812045835) (lf 1812045835)) (node (lf 64324987412501) (lf 864776896805077020) (lf 64324987412501) (lf 64324987412501)) (node (lf 16980353181) (lf 134153237331980) (lf 16980353181) (lf 16980353181)) (node (lf 3522845) (lf 81367887331348) (lf 3522845) (lf 3522845))) (node (node (lf 10182836931262867980292) (lf 13691805816) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105565532897460) (lf 1080977167783411752) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076870068535266164902) (lf 127558314950698) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342667) (lf 891820483057057828) (lf 3342667) (lf 3342667))) (node (node (lf 120957017759892) (lf 6641611572038928285712) (lf 120957017759892) (lf 120957017759892)) (node (lf 1459221259480481796) (lf 864793391090106426) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577880275) (lf 1044943978019749958) (lf 16577880275) (lf 16577880275)) (node (lf 3506559) (lf 882806686598266936) (lf 3506559) (lf 3506559))) (node (node (lf 1035923583015338118) (lf 1135009369000722456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033618214931) (lf 1135026961187274842) (lf 50033618214931) (lf 50033618214931)) (node (lf 1056887) (lf 9003001974662858768392) (lf 1056887) (lf 1056887)) (lf 783715955829489692))))) (node (node (node (node (node (lf 90119) (lf 878301993364799516) (lf 90119) (lf 90119)) (node (lf 57727112241189) (lf 1080969471201902616) (lf 57727112241189) (lf 57727112241189)) (node (lf 1089990970752647314) (lf 122605479125012) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 115457138689183988937637950) (lf 882786895388639244) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5033517067) (lf 112162266964020) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864357) (lf 112160655720476) (lf 64325255864357) (lf 64325255864357)) (node (lf 778331) (lf 122605478952980) (lf 778331) (lf 778331)) (node (lf 3178789) (lf 7231925398996240449556) (lf 3178789) (lf 3178789))) (node (node (lf 10537312389) (lf 113262784675918) (lf 10537312389) (lf 10537312389)) (node (lf 12886417588) (lf 119853210615848) (lf 12886417588) (lf 12886417588)) (node (lf 66528037642281) (lf 122607492366386) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260753) (lf 1098986069003108388) (lf 3260753) (lf 3260753))) (node (node (lf 516123) (lf 810727104206766096) (lf 516123) (lf 516123)) (node (lf 47834057990151) (lf 112162669264954) (lf 47834057990151) (lf 47834057990151)) (node (lf 9224480056519836713138) (lf 1004418179181199434) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 13691805731) (lf 7453367412465659838520) (lf 13691805731) (lf 13691805731)))) (node (node (node (lf 1597579) (lf 89620667629596) (lf 1597579) (lf 1597579)) (node (lf 61026049810471) (lf 119854821228568) (lf 61026049810471) (lf 61026049810471)) (node (lf 1098999269451923604) (lf 860285394489851912) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8658067569) (lf 91263491948556) (lf 8658067569) (lf 8658067569))) (node (node (lf 5301723143) (lf 981884785264377910) (lf 5301723143) (lf 5301723143)) (node (lf 1499191) (lf 85769960816668) (lf 1499191) (lf 1499191)) (node (lf 106994141370981130044981282) (lf 1044957719029415956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440943) (lf 7453367392674450538516) (lf 3440943) (lf 3440943))) (node (node (lf 18143619751945) (lf 1080983768276009050) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064504349) (lf 8855256909476329340980) (lf 33539064504349) (lf 33539064504349)) (node (lf 1974507) (lf 1004410481391730744) (lf 1974507) (lf 1974507)) (node (lf 3277149) (lf 6789203551122010554406) (lf 3277149) (lf 3277149))) (node (node (lf 1564815) (lf 981863890047156240) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 927847084408291392) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 74769206706184) (lf 8121147495) (lf 8121147495)) (node (lf 864780748316999696) (lf 1044956066809086012) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 13221568645) (lf 119859854393384) (lf 13221568645) (lf 13221568645)) (node (lf 32439284441139) (lf 85769960357916) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357961242) (lf 1004423672310235144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3285391) (lf 127550328635404) (lf 3285391) (lf 3285391))) (node (node (lf 10805715081) (lf 107214866939962) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925158) (lf 1135006070465789992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929278100447367282850) (lf 122609640030244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522875) (lf 101158828195876) (lf 3522875) (lf 3522875))) (node (node (lf 12550627475) (lf 138551552344184) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 1080976072835465268) (lf 516143) (lf 516143)) (node (lf 7449960495) (lf 127558314950716) (lf 7449960495) (lf 7449960495)) (node (lf 3375473) (lf 7453367402570055188518) (lf 3375473) (lf 3375473))) (node (node (lf 12953329809) (lf 95660598951960) (lf 12953329809) (lf 12953329809)) (node (lf 13758980293) (lf 119860458373206) (lf 13758980293) (lf 13758980293)) (node (lf 8389615675) (lf 891787497707962376) (lf 8389615675) (lf 8389615675)) (lf 1134996725959720976))) (node (node (node (lf 11208417415) (lf 112161864310830) (lf 11208417415) (lf 11208417415)) (node (lf 8929061901273685835922) (lf 819740899860201500) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1567305453124927516) (lf 107764957872140) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3178773) (lf 990873288056274964) (lf 3178773) (lf 3178773))) (node (node (lf 12013756563) (lf 1135012670153392192) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542169) (lf 1080969471201902632) (lf 35737953542169) (lf 35737953542169)) (node (lf 7047274535) (lf 1044957720237375526) (lf 7047274535) (lf 7047274535)) (node (lf 3342661) (lf 909828284765110308) (lf 3342661) (lf 3342661))) (node (node (lf 51131384569869) (lf 8855139796094808195088) (lf 51131384569869) (lf 51131384569869)) (node (lf 581699) (lf 864791192066850870) (lf 581699) (lf 581699)) (node (lf 2105585) (lf 1044942878508122180) (lf 2105585) (lf 2105585)) (node (lf 3219847) (lf 1044942872669356074) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 98962489376792) (lf 1368103) (lf 1368103)) (node (lf 999912930287337614) (lf 981897974907617358) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 14020102025499227619420) (lf 7231952413996934955016) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 10939449368)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307490923020316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 13690912792) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728661) (lf 107764958093380) (lf 1728661) (lf 1728661)) (node (lf 2105567) (lf 101158828146700) (lf 2105567) (lf 2105567))) (node (node (lf 9887580933094851559428) (lf 981891933230809140) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325524299797) (lf 112160655999004) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827023) (lf 81368088805396) (lf 1827023) (lf 1827023)) (node (lf 3309861) (lf 7231952420594004721684) (lf 3309861) (lf 3309861))) (node (node (lf 1237015) (lf 1135020368882270286) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 138546787385384) (lf 32439015923739) (lf 32439015923739)) (node (lf 131957033582820) (lf 1004413779524010034) (lf 131957033582820) (lf 131957033582820)) (node (lf 3277139) (lf 1098993765584617508) (lf 3277139) (lf 3277139))) (node (node (lf 86441664369572614215221262) (lf 918836588229115920) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504384708614) (lf 1080966172667281466) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727597867061) (lf 1044957722653294666) (lf 68727597867061) (lf 68727597867061)) (node (lf 89619861536784) (lf 8560280143281303289912) (lf 89619861536784) (lf 89619861536784)))) (node (node (node (lf 1089541) (lf 95668450738216) (lf 1089541) (lf 1089541)) (node (lf 16040452263) (lf 138546787385368) (lf 16040452263) (lf 16040452263)) (node (lf 12617996332616565440534) (lf 105012487749640) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8658034785) (lf 1044926379994693644) (lf 8658034785) (lf 8658034785))) (node (node (lf 13892722831) (lf 1135007172595253302) (lf 13892722831) (lf 13892722831)) (node (lf 65424633258023) (lf 1134992876326813724) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876163) (lf 122606686879780) (lf 1876163) (lf 1876163)) (node (lf 3162419) (lf 9002920916466635718676) (lf 3162419) (lf 3162419))) (node (node (lf 10330428900450345598996) (lf 1135026965952036954) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723839311925) (lf 837768493180338228) (lf 68723839311925) (lf 68723839311925)) (node (lf 1974501) (lf 1004418177973239864) (lf 1974501) (lf 1974501)) (node (lf 3440993) (lf 7231952430489609371686) (lf 3440993) (lf 3440993))) (node (node (lf 2214830105) (lf 1080943083460100112) (lf 2214830105) (lf 2214830105)) (node (lf 12175328513094792527882) (lf 1080969471202164800) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880247) (lf 882780298318807048) (lf 16577880247) (lf 16577880247)) (node (lf 927831143100301328) (lf 9002920942854914785348) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 2617319431) (lf 131954482479144) (lf 2617319431) (lf 2617319431)) (node (lf 92487031301390908245950482) (lf 6715425576528734748700) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407855819) (lf 1099000913752653832) (lf 138003407855819) (lf 138003407855819)) (node (lf 3350935) (lf 1044942872669356044) (lf 3350935) (lf 3350935))) (node (node (lf 1812111379) (lf 112163273834560) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 100063611633704) (lf 1515577) (lf 1515577)) (node (lf 7047258149) (lf 134155384815652) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 111055640805412) (lf 3350935) (lf 3350935))) (node (node (lf 14698373275) (lf 864770297587499024) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 8855364995867386429492) (lf 1564847) (lf 1564847)) (node (lf 16175194319) (lf 891820484734795844) (lf 16175194319) (lf 16175194319)) (node (lf 3539313) (lf 8560280133385698639910) (lf 3539313) (lf 3539313))) (node (node (lf 319523) (lf 105557411561496) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 138552156323926) (lf 1695823) (lf 1695823)) (node (lf 16980599019) (lf 1098953083654012936) (lf 16980599019) (lf 16980599019)) (lf 10939072536))) (node (node (node (lf 22541666230281) (lf 981880387217866798) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339638579221) (lf 7600896313666168111132) (lf 31339638579221) (lf 31339638579221)) (node (lf 16980353243) (lf 122608834625548) (lf 16980353243) (lf 16980353243)) (node (lf 3326229) (lf 6789149498030877360148) (lf 3326229) (lf 3326229))) (node (node (lf 1220629) (lf 13691543638) (lf 1220629) (lf 1220629)) (node (lf 66524279119897) (lf 13690912808) (lf 66524279119897) (lf 66524279119897)) (node (lf 15638257863) (lf 14965768234) (lf 15638257863) (lf 15638257863)) (node (lf 3293511) (lf 107756703416356) (lf 3293511) (lf 3293511))) (node (node (lf 121506572230805) (lf 864770297587630096) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630403) (lf 981896881167351862) (lf 1630403) (lf 1630403)) (node (lf 8255332435) (lf 1099000917779185732) (lf 8255332435) (lf 8255332435)) (node (lf 3506557) (lf 8560118010396182773810) (lf 3506557) (lf 3506557))) (node (node (lf 56628540203047) (lf 864791188308672536) (lf 56628540203047) (lf 56628540203047)) (node (lf 7584096335) (lf 9298239990318203011150) (lf 7584096335) (lf 7584096335)) (node (lf 14020102025498824769596) (lf 909801896486076424) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 13087014936)))) (node (node (node (node (lf 1335429) (lf 89620667351068) (lf 1335429) (lf 1335429)) (node (lf 10920940896786378440712) (lf 13691191320) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 2007261) (lf 122610311200831) (lf 2007261) (lf 2007261)) (node (lf 2056383) (lf 111055640756236) (lf 2056383) (lf 2056383))) (node (node (lf 1206980094170578948) (lf 1080971125033140276) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 134702322573461) (lf 927827291588378652) (lf 134702322573461) (lf 134702322573461)) (node (lf 876645) (lf 882786897200971796) (lf 876645) (lf 876645)) (node (lf 3309863) (lf 882786895388966932) (lf 3309863) (lf 3309863))) (node (node (lf 5838675991) (lf 13087014998) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109979) (lf 8855247898978539700270) (lf 138001260109979) (lf 138001260109979)) (node (lf 8255266891) (lf 1004423675128807474) (lf 8255266891) (lf 8255266891)) (node (lf 3490135) (lf 828753594659717158) (lf 3490135) (lf 3490135))) (node (node (lf 1564833) (lf 112159850496016) (lf 1564833) (lf 1564833)) (node (lf 1630405) (lf 927853686309896256) (lf 1630405) (lf 1630405)) (node (lf 13724918087124272316468) (lf 1044957723190165586) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 89619861667856) (lf 945863679390810172) (lf 89619861667856) (lf 89619861667856)))) (node (node (node (lf 4630585349) (lf 107214866432040) (lf 4630585349) (lf 4630585349)) (node (lf 1433745) (lf 837755296490520604) (lf 1433745) (lf 1433745)) (node (lf 51133398278219) (lf 882780300131205128) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657838145) (lf 828760191729549324) (lf 8657838145) (lf 8657838145))) (node (node (lf 13892706439) (lf 112163273785402) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 95665565057064) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892547) (lf 105015708942372) (lf 1892547) (lf 1892547)) (node (lf 3309875) (lf 91263491948580) (lf 3309875) (lf 3309875))) (node (node (lf 1269787) (lf 13087211616) (lf 1269787) (lf 1269787)) (node (lf 11658900736126696767540) (lf 864790090944610356) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 2072805) (lf 107764957872188) (lf 2072805) (lf 2072805)) (node (lf 3162467) (lf 8560118003799113007142) (lf 3162467) (lf 3162467))) (node (node (lf 2214797329) (lf 837755296490422296) (lf 2214797329) (lf 2214797329)) (node (lf 113813212455051) (lf 9298239982621621616704) (lf 113813212455051) (lf 113813212455051)) (node (lf 70926621122665) (lf 6789068426640514777096) (lf 70926621122665) (lf 70926621122665)) (node (lf 981874338628845584) (lf 9003002008747719229510) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 4764917767) (lf 810743601377476654) (lf 4764917767) (lf 4764917767)) (node (lf 133602945179827) (lf 7600869292068403839004) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956933029609626) (lf 12818087948) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 81366679322644) (lf 3293449) (lf 3293449))) (node (node (lf 3422773267) (lf 981890282822516800) (lf 3422773267) (lf 3422773267)) (node (lf 66524279136309) (lf 1080966172666970152) (lf 66524279136309) (lf 66524279136309)) (node (lf 1908965) (lf 860288695038050342) (lf 1908965) (lf 1908965)) (node (lf 3506497) (lf 97860561813540) (lf 3506497) (lf 3506497))) (node (node (lf 51129237069845) (lf 79172890460176) (lf 51129237069845) (lf 51129237069845)) (node (lf 96718788228421268288241696) (lf 981883681256456244) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911023) (lf 909834883244310596) (lf 16040911023) (lf 16040911023)) (node (lf 3252619) (lf 101159096746026) (lf 3252619) (lf 3252619))) (node (node (lf 1466531) (lf 6442778648) (lf 1466531) (lf 1466531)) (node (lf 61028197556295) (lf 1135026966556016730) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315707) (lf 7231871349203642138632) (lf 16846315707) (lf 16846315707)) (lf 107214463729688))) (node (node (node (lf 9731907717) (lf 1080959579020197934) (lf 9731907717) (lf 9731907717)) (node (lf 64325524299827) (lf 9297996768450533867548) (lf 64325524299827) (lf 64325524299827)) (node (lf 139103053766813) (lf 120952655151116) (lf 139103053766813) (lf 139103053766813)) (node (lf 3522841) (lf 8560036929110215540756) (lf 3522841) (lf 3522841))) (node (node (lf 10182728842672787832836) (lf 13691805792) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279021593) (lf 138552156323880) (lf 66524279021593) (lf 66524279021593)) (node (lf 16577781959) (lf 122609640030250) (lf 16577781959) (lf 16577781959)) (node (lf 3244363) (lf 120952453562404) (lf 3244363) (lf 3244363))) (node (node (lf 990879889489084564) (lf 1080943082922639376) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 178127595151426) (lf 7600923351756606799930) (lf 178127595151426) (lf 178127595151426)) (node (lf 16846332147) (lf 990900782491205702) (lf 16846332147) (lf 16846332147)) (node (lf 3408255) (lf 1098976173398392882) (lf 3408255) (lf 3408255))) (node (node (lf 127005875364007) (lf 112162668757016) (lf 127005875364007) (lf 127005875364007)) (node (lf 184725470445646) (lf 1080983764853325914) (lf 184725470445646) (lf 184725470445646)) (node (lf 17249050845) (lf 8117450172732132589576) (lf 17249050845) (lf 17249050845)) (lf 138551552344088)))) (node (node (node (node (lf 1335431) (lf 89620667432988) (lf 1335431) (lf 1335431)) (node (lf 10994736874783047434250) (lf 1135020364117164056) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 2007189) (lf 105012487553032) (lf 2007189) (lf 2007189)) (node (lf 1958079) (lf 134148203511820) (lf 1958079) (lf 1958079))) (node (node (lf 3154255887) (lf 1135014320561684532) (lf 3154255887) (lf 3154255887)) (node (lf 1098979476296319124) (lf 1134992876326535196) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 843843) (lf 1004413777510744084) (lf 843843) (lf 843843)) (node (lf 3244331) (lf 990873288056471572) (lf 3244331) (lf 3244331))) (node (node (lf 12282159251) (lf 138549404860502) (lf 12282159251) (lf 12282159251)) (node (lf 137451705688218) (lf 112161863680046) (lf 137451705688218) (lf 137451705688218)) (node (lf 1958123) (lf 1099000916571226162) (lf 1958123) (lf 1958123)) (node (lf 3473755) (lf 945847186716180518) (lf 3473755) (lf 3473755))) (node (node (lf 1564827) (lf 8043708236831480463376) (lf 1564827) (lf 1564827)) (node (lf 1908933) (lf 1080976073640771648) (lf 1908933) (lf 1908933)) (node (lf 16443662517) (lf 1099000919389798492) (lf 16443662517) (lf 16443662517)) (node (lf 810737552788455440) (lf 1044943972181000252) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 2483200005) (lf 13691805736) (lf 2483200005) (lf 2483200005)) (node (lf 1974465) (lf 85767678656540) (lf 1974465) (lf 1974465)) (node (lf 51133398212635) (lf 909832137216704520) (lf 51133398212635) (lf 51133398212635)) (node (lf 3187075) (lf 909828284765110284) (lf 3187075) (lf 3187075))) (node (node (lf 18143082815497) (lf 102265520914490) (lf 18143082815497) (lf 18143082815497)) (node (lf 135802102669479) (lf 112162266054696) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925283) (lf 107764957872164) (lf 1925283) (lf 1925283)) (node (lf 3522871) (lf 990883183660941348) (lf 3522871) (lf 3522871))) (node (node (lf 10537361555) (lf 131954482544752) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 927853685504589876) (lf 1564735) (lf 1564735)) (node (lf 1957999) (lf 122608834625596) (lf 1957999) (lf 1957999)) (node (lf 3260777) (lf 945847186716327974) (lf 3260777) (lf 3260777))) (node (node (lf 6509830161) (lf 85768349646872) (lf 6509830161) (lf 6509830161)) (node (lf 8043708269824413548682) (lf 113263388655694) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13872528070710259417144) (lf 747672307484622856) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 1080953530431176720))) (node (node (node (lf 11208302727) (lf 837765199141748782) (lf 11208302727) (lf 11208302727)) (node (lf 6863008549520194945170) (lf 8855247889082935050268) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332555816989) (lf 105015708942348) (lf 53332555816989) (lf 53332555816989)) (node (lf 3244301) (lf 882786895388770324) (lf 3244301) (lf 3244301))) (node (node (lf 10403094675) (lf 1080969474624847936) (lf 10403094675) (lf 10403094675)) (node (lf 31339772715033) (lf 927847081589604392) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892455) (lf 1004411579695415334) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 1098976173398310948) (lf 3195205) (lf 3195205))) (node (node (lf 51129505521677) (lf 918820095554453520) (lf 51129505521677) (lf 51129505521677)) (node (lf 17248559289) (lf 1080962874669400116) (lf 17248559289) (lf 17248559289)) (node (lf 7584211049) (lf 1004418178778546244) (lf 7584211049) (lf 7584211049)) (node (lf 3449251) (lf 107756703416362) (lf 3449251) (lf 3449251))) (node (node (lf 10773348927599102173218) (lf 864786790262095896) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 131405532717255) (lf 131955086524528) (lf 131405532717255) (lf 131405532717255)) (node (lf 2072701) (lf 74770817564680) (lf 2072701) (lf 2072701)) (lf 107215269134360))) (node (node (node (lf 2885787659) (lf 1135014320159031342) (lf 2885787659) (lf 2885787659)) (node (lf 33538930286629) (lf 8855301932278463594524) (lf 33538930286629) (lf 33538930286629)) (node (lf 139103053652125) (lf 134148203995148) (lf 139103053652125) (lf 139103053652125)) (node (lf 3359007) (lf 882786895388819476) (lf 3359007) (lf 3359007))) (node (node (lf 10182836931263069331460) (lf 138552156643452) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 105565532897460) (lf 113257751363624) (lf 105565532897460) (lf 105565532897460)) (node (lf 1908841) (lf 134155384815658) (lf 1908841) (lf 1908841)) (node (lf 3490127) (lf 909834881834975268) (lf 3490127) (lf 3490127))) (node (node (lf 270359) (lf 783705506442493968) (lf 270359) (lf 270359)) (node (lf 1459221259480481796) (lf 9298023806540972556346) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577880243) (lf 1044957722384859206) (lf 16577880243) (lf 16577880243)) (node (lf 3539327) (lf 990893079265771576) (lf 3539327) (lf 3539327))) (node (node (lf 1035927981061849222) (lf 112163071459352) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470512453668972421186) (lf 131949449314400) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1056863) (lf 9003056017858387312648) (lf 1056863) (lf 1056863)) (lf 878297595318222876))))))
set_option maxRecDepth 524288 in
private def p24716 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ce4253418f8d06063a340c685031d19fe340818e8c9b19fc0c7400f8c9a003a324c649001d1916322800e8c87190c007463d8c7a003a189c34306250c561a183148897121c2254447890e111a216c489085910c62448430885f12242174433891210ca1eec48b07b90eb61b483ac87630da41d8440386d6100a249c485092541860e090608a9b0d2c2a64657891a195a1b0c34906c1414e0ea9052a09f0d2c827501989f64062801c637200540e628d9038a02f0dc480b501d8b0a40727f5c3651fd540061a190009ff30d9c7fc4fd586963f52119c34f04650fb624783ec88a3123422843c586e20f121dfc371077d0ef61b883bc87cf123c1f343e5891e0f921f5c48f07d50b1e1a682c685970d3416542cd869a0b3218dc34b06350c661a5831883ff07540ff41fb83aa07ea100c1d50401097e0eb825e84c7075c131440786e6101a0fcc1d503f10b161a682c485930d34164426783ae099a130c1d704c109960eb8264872b0dbc1ca43c186e20f021e1c37107851166246845888ab123422a4453891a114a22bc48d08ad3f0e1b88fc2898b0dbc832431d898a0c720bec1d702f941fe0229055021941f6097907b8e5e19ce3af867283fb13ec0fe507981fa41de81a837ea0eb13642879073896a168a34dc75f0d3541c60378dc2a0df1af438bc7330e2d1aee3af86baa0db050c0b9506b8b2e0dfc834c6e50ea9419e33687548463188411881aaa0cb01a427d8394816b02d4058802ca0c712dc010900ea0c3121431b84929ceb06cc1918dbb827205aa6d8c14d015606aa33ec6db0cf92b2e0e08e748a9b174c18d454b8a9a152c26349ef8e5e1d763af875c907720ec4f789cf05ba272a4f7c2f505c62b2a41dc2f705c20bcc4f747df8fbe1f4417a883a8fbf0bdc17987de9b5b37cc6d981611b7936966d68db102ca059c6d24db19b7605846d84db989e2143a6d6cdb91b5a058c6f8505f80be4166022807886fb0d9402080fb206a0df216dc2db20b141760a08172a0b7214c47282f10fe939d624286370926401c1ac4b679cea38b40b08f40863b12dc01081fe85bf0d2c18e42db85be0bc416d8ace85bf2ba416f8b66a0b327cc4ed82d91411415e00c802100f1415600e8078a0a7017c0ff505189f213d4310424f83a6093a827c5d306392e1e5d08a8f06462e1a1b0c63906c141360ea84f103f5412e04f822a863f0d2c18f50498696174c18f5047828605e2822c6250b1e17aa821cb29207d4106266850ca05f40bc4eb45538aae154c263503f83a201fc1104fc9899a0df2594c69d0cb527ae7e489eb207e2c9417a8b28a07f0b6c1718b3a93d73f244f589e105ba278a81ecbd317c211745ec46fb86d2146c37d9038a0770d2c2bb857b063540e60e8808704411b9639486e48cdb1ca4336503786ca058c7f58ffd206b1b9c337c6cf0cdd40ce25984b50bb93f3627d8fcca063185c309861103ee0b340d18232a05f08f44a4823f07ea27623a4c76b0eda1d22816c62b06ad40ae0608996a0531a74343502786de123c1ca50258466022405c83c0a047021c10f46af8eca1aba810c0af0191407e80f820f04123ae280fcf2f040a3b8a80ec0eb080d0ace1a282b2a037194436f50038682400a1bdc03706f501961b7806501720e520fec1d500d208bc0fe5019856e3f3280bc14502820efa80ac3f507de2652809c6d10d4b1dd43524197832e069c06450118e5a19e63b686788b9f173c2e684c6a01f07540fe4fcd83aa3f32806c34906c1402e26c850ea01304ec22443e9891e02e41f450078dae1cc63998730a00b0d1416c900383820d6a800c5cb027a0c4a7ffc48d0696176c310417d8b0a03ac131417b82f606440be4ffd84fa034407e4ffb899e078a7fcc4e900b20e3a7fbc20503c201c47fac6890ca31d9c3284ff38e261dd43384ff18182024a1bbc36506ed077e0e681de9fdf073401d81e49fdb073414681e486ff0d941bf46478c8e1d4c2cc46f38de61d9436e4feb89a201041bf4fe981a603f27f3c4d3052207927f2c1b5031e124c33f87750e553f8e07e8fe18d1a19ae3a2866a9fbf045c2d48fdd826616fc7edc6750e661d827ecc345022a16ac15a8fd78b7e1d4635c87750eb1195e2e884548c97037408646418996194432b86410c961d443a08597093a14327eac5d90635037e263855b0aee188206ec0df01ba06aa1f4c55907d13f1e0eb82971f8d1a6624783e88c9f193c34c4fd18d2e1bbe39486ee8dd31d94379463f8c7e1ba2002c005000609dc7e8473b8dd21d9439d469d8eca1a7237ac6eb0de91c3e323870e9fa713941c6473d8c821cf27e8c30b0ada094235ac6470d691bae32086ea8df70ebc35986a28d2b1d9c34a46b38c961bea349c7650d251a7e35987570d3d3f3e090811f00593f3603481fe9f971b0c3ba876886b30d041ac4fc99f923f2c17782d713dd3f2e7e48b6705aa28227e4c2e905a20b9c4f94fc781c215ec1314fc58326066c0bc4fc3828205141e14fc1832a06740bc4f919f220a3477441e1839a0782136cfc31f823f1477d826d1eed3f0e7e1828304d609fc76f4fc584e20a1c76b4fc19f823f0e7e18277051a3b527e1ceed04e63dc27e0cee11eda09ec7c14fbf85ce0ba43fa437986ca0de27decfbd1f7e00c401a8e009f7f3ef46da803b1b493ef60198039007e369a7ddc1c106ad) (q (ReplayFast.packedGroup 6 0x185e324868e877f0efc0cfc617033e102c20a84549a570b6c1828d2aa29f0d341a784fb00d208028a6c34d069e41328a5c03f050a04a43a643bf869a0d3c1de83bf0966006c10051498bbe16628a3c0db080545163478663012d450e08981e4a28313941c4513f810e146c1d8513d82c203f289dc6bd0cea04ba66bccd722730d341a4830499af0d341a482db19ad44de1a5834d01d703ac2c28266a26b148c29e5133a262077234fc0010006088434f8250a2631a3c3318092a25f1ab43b9512d8af60982599c323166544ae03f80968d17197c345506f869a0d241804fe1a0de43ea528ca5314a20c94531474d81f63f843a6512989ca01441c75127807e449607d8fe103c543ce02190f2a24715cc06d8400a2431d142cb511f8e8a1a3288ed06f0865446e1a6834f2233017c0fc51178686171c3425115832a06740b951138db21dca888c043221f0ddc853d0a703c115fe2c1857ea21b171c2f6510b807e0772884c1c302f13fd601a820f09a60a1c0398ff503c5441e027803700e6406c1bc51058b52045c31781bb025e19c433a87130ec210cc2df8385220713fc1d25101829e176c22a50098c524022056c0ab015a00b2189c1390b8e0c4a87fc5b1059943f61c08426a1f716b408e82b4a1f3118c0b650f7822e16a421850f5848a162415150f389aa0dfa84dc32b21351afe35f8734a1e33f3c0168255059141960da813b08be419424950ef85c604542d582b4a1db11744e24bff837604ca074c5a90b75039607480e503552fb650c846313752fa60848172971b171c2e28b8c935f06e4197862b05ce0d5a4d5c143063d26864d08bff135e0fc45f649a193420fd41f98be8934326ac1f789a0a1d7156405c83eaa19b047486650e984d2434c13646c58d8a1b4a840c1c12101266e4cd8bdb07ea2f7a873c6d106b543960a19048a1c704742d6818f0d7a0aca870c67f21bf19cc095417d82fa052412f50dd89b6168a86dc04f03e5435e0d182cc82fb05f486b8260a1b317142f650d78b06115286ac1e7048a0b32868c11d21a1434e070825ea013124c80485eaa1a312241a185ad048e0acc35f8772a19f0dcc1b88452a19b16b415950cb803a0432864cb5f0265431e0a481aaa18b067434c509b8272171c84d816c96bf19cc33f4457833a115a32ec6eb0cb92d6e01e8b5186fe2d260498a618cca1b9a4c5c73d0dbd191632285351691226e0bd8fc102f2431c064489988ba4182322cb5f0c8a262c5ad8b5114c2070c862889b113240840bd8179218f011403a90b896b70fbc5ad50c5969211ec53050c3808a43068028078a17f40242494a6196b629845a44b639be23d041028ef694c3298429d8b62a17b118c56550bb8ce6421e36a835a96770e041e64a6194c242ec59d81b321221b5c3989086a17708f44c58645047e2d7a322c3f516b5044e853837e8223044c088824f0d6a191218ac139062942e609f814100590c561958314a16f05140bc457f8afe188285ac6b30d0517662ec831ea16718f434381e4a1230cc484850b182720c562e38314a15f18ac856c3590bda42ae3a986d2a153078c853c6910dcd42961ab904b0265428e7e782caa143176c22c509f8a5e131a84ec11d0865426e2f6867d8cfa1dc284cc13d0891425e02f900ea12b13c48075093822e04ca848c62b06b1423e0a28456a11b0674064508b8b8a1122844c14f0bb6115a843c46320c142160d990838c6a0d62840c63706b14196808816c8e9f1b643a7505b8c7a1b72825c6750dad40de2a4822aa05b13c482950258b8a111a811c0fd0016025a804c7530e59401602d805d03553ff626b850e9ff7063c39c4ff78a9e0faa7f6c01b00f13f9e268906a9fcb135c6dc4fd98b8a1d9a7e9c6291f93118c2494fbb81d616141324231869e08c26d8c4851fc920ee1b890248fbf00d47fb477f85c63f623bec48d1b611dee01b8fc88df7021c37d47798fbe416a3bbc34720950b6e41d82da8eeb0d04816437b86ca0dea3b6c041206d1dae28d90228ecf121c804476586ce3f4a3afc03f1fcd1d5e2698fec8e9b07347fd47338c6e4012394c0411ff9092e0e9824a83bb07340ee435b86820d6a110c1d10441087e0e8821e87130d9c1c4438f86ce0e3a15ac345056907ce0e781f283e3073c0f841f5839e07d2115c34704550ebe1b483ae83c707340f1421d83a208720f2c1cd03c909460e98250849b074c126472186823eea1abc34106ad0d561a083548db701041bc440186d610021c5c36707150e361b3838c87ff0dac1ff4449890e1122340c6db0d011b6636d86d88d8f1b6c36346bf8db61afa356c6db0d5919de36d8676831f1ccc0c7467b8e6619ea37fc7330dfd1b3e39987208ceb1ccc33a400f8d9e003a366c6cf0d991a4636786908ccb1b3c33246598d9e1962324c7290c91198e39486628d531d3435447158ebe1c5228ec76d0a391d4e3b6876a8e371db438d46c58eda1b12342c7750d0919363ba864c8e331dd438c47138eea1c4a361c7750d851ae63ba86b88e8b1d143a947278e8a1c9a364c7450d911b063a286c08e4b1d5c39247058eae1c1237bc7570ded197e3ab865e8e071d9c38144a78eca129a31ec7650c791c263b287088c0f1dec30347738efe181a3a1c7770c0d1ce63be86068e6f1de430346858ee6181a28ec7430a39129e39b84a68d07) (ReplayFast.packedGroup 6 0x18d41aa4c81a15617aa632c28b1aed317663d84cd18ca450c8b88c5500820dfc373866f0d2231748a78c81082e31e40b280fd051631628a7cc65051e453a62ec48d0196034c0688c7518ba1614203517198f631942668419083e103c63c8c8118ea17942b5917106fe1b8c3a28599051a31628b8c04318b1453e0f18c58a2873194266917118c2450c1348c590086453c62a82990526320462e856d06fe1b8c3a285990832179463c514f98ca31640219175052a453c640517581de319462c804304d20a8c62e80d1082e0dfc63c86e702ca19bc07e5143a286306c1098c58a28731640218c5918ca13348ba8c550516450a8bbc373203945d68b88c6118b2081c62d905f22e708f4183517184223162637cc6f098a316a8b7c48d091e0ef629183bc8bdf18a42f7516d8bb6053c18f50ed86620cac4fa50ad8c56171485645718ae2171c12849ef93de124a4dec9bd21da26fa8b5c98b0a1542360c8908ca2d301640f84fc781023f1a8b3c0fd0cd619828b2c3f108cd458e2008009071d458614781611fd145662e88450a2af0a2c0b08fe303c944de29183c0a2170204049407d86d6036403e863c9b5f1394028838c9a57100c8ab87649a2b0adc0ff4d1189ce436a682c66f01f532a601d80351b5d32260a583188d3f036c13982511a56079224cc69f0932077c343869d0d5e322234fc24d0d3e1ad434681dc992300fc18580d104421a8434e86b50d0e094424c81e49913093412584a30016088262bcc570ebe319c6548c8916da09cc13c8c90991313540218c891a0a0a2c0f2868f0cda34440b284171a2932a66548b6c9a2303f4069840d1a21406e26a8d778086079268ecc710b7532a66548c89052234726b0c4d30ada078c1278d2b8d5e1a1a654c27b04f232a2680c0db0ae6100a63ed1530e712db626a8b6c98e31b643b14053839e020c029800e98a3193c3734c0582520df23afcc57048a09ac3af84d509a635dc6b58269052a0a5c6928d37192a080c01f8c0522161a3c33680fd02ca105c6b0475f85fe1d7a602c0cb1a551d7e6338d01203631441358043226e073c6028c7118be457c63e829122b21d7a8afc34b069a15ec14a8260a2b315ac069836b04d6073c19f86870d1e1a34384866d0e8a10042018fe901f6165c2cc85a9022e1714230813b035e18942df8fdf0ec2013c367818f0c7a02142244d019a02319a690c3250b2934061a6834b21a60a4c13482451a020d341a4915905b634828acc043229f044c3ab4d01808609ac680820322b145362dc8596a037319c021826b040e443a7e3c4370761335e0b1912a84d709ac66b911b032e0d3c1a48d998a6a090a6c6c3d1075d35f6272850a8deb1bd41d74d55869e35161a48197048534ce06980fa9a030d346998fc71a0109ae66b914d04d534ae069834b069a44dc133857b1b31346603f8cf099f700dc1bf901b00e1309e377868293d7191c37643bf842a00dc37386df0cb21cf403982e320810bfe1a6834905b509ae1df826b05fe133c2668cbe85ff359c26a8cca84d70efc66b826b13d60bfc88d8c2698931aec33f4c27a29e35f46b38c4900a2010c1a6834f03f207ec8aa801b0966137c68c8cfb03ca3514343830b0d3a18fc81c838d1b1a0f3c1e04bd581a62dbe0b280fc8d1312cc29e42ff99ae0efc4f5826b05fe1a2413589eb22b6010c1b281cd0426446c8aa8b6f184e15b461281e50d0e18fc253851b17a91a261df8cd71a56335c1df868922be078a344c6890e7a335c8a783bf1a9a13946aa850ca2bb0a948ae829c9aab0d341a485b9060a349217fccd7077e27ac17f826b16da0efc66b8d6b09b616846aa8d2b842634aa6aaccd7229e0efc6a684e5069a0d3c0ef86870d1218fc39e850b0aba14f425985230402355402683d10719457e01a8d2aa2bb0d2c1a690e781c2099a837c11701d22c8e7ed812e93d70d341a482db060a32da17fcb23069a0d244f582fe996701440394b2384d60c048af8cb322ba41bc6988cfb1a8a0d2c1a6834906162cb459182dd0c8932ce659911b189132ce180915b0422446c8378c2a86030d341a489eb060234925b5c4bb0b4509ae13490e704d632fc68482731a6d09ae5b5826921ce32cc135906f196d32ee31e865b011d09ae1358cba985f29848954b6b84d2457c139916100860dfc5b5911b185d458688d8d45042630ba8afd0e71a324444109911b184d0bfe17f8cb6a2bb010c1098b6b06fd45561a5834d069e45540fc515b8086456608981e2a2ab007413384b503f544b6028812900e5439e1a5834d069e098412f84b5003a08026bbc34b069a35ac8968d089ae701fc0494d2ba23630d25ead14f069a0d3c0fc81fb2236013400d84b3187630fc1e083cf0ec92dbe8a7834d069e137c272820100be30ea5b6c04322852dae01a90a6963f1c5c39c4a0f8a360eba1dfccd7229e187c0d383eb077e283c66b914f069a102c20a819f16d62c7c6bb8d73086e28445ea8b6f022e43bc2d4911c963f335c8a781a70c3e0fac1e88b1e96d70d341a48d2a963f0d341a48b97177e2dac5e18a0d037618bc16e90ef0d72439a507ca0f069a335c8a78b6d022a0d245cc81b906962e040cf8bc7027a0d3c58f861f034e0cfc1f58bcd1776455487751578e1e1bb28aac6bd22a7122c054818ea2a301cc328868903c11d3606882790e99))) (q (ReplayFast.packedGroup 6 0x54c284c3f10121046e329851b19fe128c3298443001a00f404184cd06fe1b74384843708060ffc08d80cb0dd202041d686df0e7a1b8c39387450dce199424d85090d0630642c985e518661334109850c983316e41e6848d17a2441450846838102123403680450d6616d42dc83cd142204c41e886710e2610ca284c6530886003401e8083099a0dfc36e84370dd202041d686830a111ace2cb8269021a054c8b280908d070e741e88cc28a13194c221800d007a020c266837f0dba1c2421b86e901020eb436f873d09361a0c284848d07de2fe2341c0830b6e16d42518c091895003620780831ab235bc6af84cb0ad6321c60c843706d23f1c37c86b30e1e1a0c0068402990f123c27384e518f733742628d509897144c24185170e721c5c21b83ff0806046c2198385074914a60af80bf0a52024260cc51b19e5305e2f28d3a977705e4086443f887e10f47fd4ba5891e33a42628d82952b038413244438886103c6ca44438ca6362c0418d9f152a10746b284cb06fe1b7c39e86dd0c7e28a460b8483091a123c5d285b918320e741e68d7b07a228345dd8bbd177e0e3408b81bb025e110c02a8b5e9833194c0418d9f152a10746b284cb06fe1b7c39e8a29035206642478c471832142c1e680c9202a40aa60cc21319912e960418a290996123c2868ba5188e08346728be7898a0e925d2cd8b091e0e741e68d7b07a22f0a54ac03d083a3592514c48f09ce139450fcce5098a35ea329c083083e329464f80810ca6104464c84cd007a0dfc3738665143d194e6528199034205d451484db091a328c21b8653191615ec6498167151214ec2d146538ca61c3437b8fc71467146c6434a29810209a4641803b0e6e1a3c3318a1f812e26560b38c928e6f133c7f74653886e340214bc57b01c20a5c132457182ce025a041c083082e15c46b48c7b007a0de439b8d9d194e1b9c332865319f91cde20f80828d8f0f248b7465398f615c46b4803d19ad169e3ae87368ae3106c04145298ca601c2235c05909d20e321edc56b14523fa2041c0831ad20e841ed4469891a123c1e8843715290f6e0418d69189610546ce8c7b035206640d0841d194e05d40b180c901820e044af40d587022652041c083007a31ea041cda309a20dfc37187450ae215ac04180d51a0a165a06aca1f1b4615c4268837f010603bc1fd84690dce19941ba842701aa03d467e912b18f5035622d8a1f0ad613441bf86dd0e12034c20085a9022e1b8c3a286e70cde1ba41b28c19090612347f4859902a606bc09d85df0b8a189424080d50b7e0b3c09482f518960e746bf83db0792363a1edc60f0332123c1e883db1b6240345d243db810a01541d784a5001d035609d87610eb21b3c0c786850ece02141ed8513075d020e6d185710ad611a4268837f0dc61d143738665194e020c3638598810728cc6538da30ae215ac23484d106fe1b8c39386dd0e121a4c31f837506ca287c60c8483091a123c13482ef0b1e10646ce84370876363c8b78cfd01aa11ac0a981af010610045fa80cb0a5245fc086408383a2045c2d483fd025e19c4389864d0866020c02a863c81ab287c0dd862f01aa462c7ef40d5943e18bc0dd8c190906123c200800901aa04bc33886750c9a1d842df85a70b560e3c6bf84c519ce08940fa4a33994e368c2b8856b08d213441bf86e30e8a1b9c33285930d8f351c246848f086e11846c78523078a31ec03d80968ae311a46d184d106fe1b8c3a286dd0d5e1b9c50f8c19090612346cb8373203a346c51980538ada19bc268836504fa1ca406885990b2e06bc09d857104a2093c23084470656045438e87230d761b1c34090ef00a642c2234cda309a20dfc37187450dce19bc36e86af06ca287c60c848d08d2365c1b9901d1a36074c2b684091b3a103c653827d0e5203442cb81af02ae093c08e84630b310476241848d091e2fc45f3811d21ee029c83ec7150cfd11a66d184d106fe1b74384856b0806034c65384691a8f10646ce4a25822e06ec314907d092511a66d184d106fe1b8c3a2856b0dba1c2420180d3194e032c3938d47008a4634134810d02a62894234518f85ee3f7a6a3c4d106fe15ac37187451a8e463651285989a8f13441bf86dd0e1215ac20180d3143e0ffc3718d47144a1c9c3a284d106ea11948828592a31701b4882518980c2409a8c0c75d0cfd191e32386e2a0cf2d1452a845f1685267e06083d1133d351e1418d469a0b0a3c6a34a33881e329a517cd050dcd0f66215842907b20f5c7fd4a1fa302106465384171b4610246cb80d3082a35a40208feb0dce19bc07d8a1f145e0ccc6a34a2f883210542048417194e35a46cb8da300823fac0699170942b0fbc50a40a78146029c31e4a1f943e10648c04a1f943e286465391810bf2368c6a3828f1b46460420a84091ad2365c02084d101a615ac8334a1fa30211e42478a1f145e0fbc29a8a32a30336748c0848d137a06640d08178a30f12348bb5181a3021854307841f0bf546161668302a307081488351819a8e36740cc81a1194e05dc0b2853b137545fe00983c4a2fb1854307917b8b4217ea833c0fb1453419c2cc4a258bca351a4dec9bd22f628942318a28a2f7117c2308a2ea2f304240bb4bc7891a2f1c22e8bcea2eb45dc2135171a06a03da8a7c3ef1775194e32f8652a287024c32f8642a157) (q (ReplayFast.packedGroup 6 0xdf41278125056a1af420687170c8210cc200498b854e0adc68680d1049d140e3b980410a0607c23efc48f182213146054503892a1274281477389ca139c24a849d09fe144c0f8841f00862e94281d06b06fe140c8544755a23e078a37fccdf0cd3017c68a46518ca219a2379c03f01f51ace69f84c519b5057e68684c519a9044e27384e50b6a1acc8c381130d06057c019864101a61bca320c48f19c613146ba415f82be172627f851c82bf13fc0af85c90a25057e27384e50b6a2e942dc81130d06085401981290de6002432080728227139c27285b5092a12742e4815f0dfe044c5d285b9074241ac643411389ca17240af86ff09ce16d424a841b190e044c37f849503e208440f14743891e2d3420b845f14511bfe02083a1190d1ace27384e50b6a137c0d2861b059217240af86b319be1bfc019905318791bfe27384e50b6a17240af86b319be069430d82c909be414c2e4815f09ca139c2da86b31a1a034434186f3825213942738495093a301407d8c870cda106c3aa914d17491ace2738495091e13141ce8cd518460e5c068812906fa321a341c48f187a131461145c9883e1722329c49506fd17260f884e709ca16d424a849d174a16e420e8c87008641aa2dac48f1a52131466c4593891e31ba294c04f22a107c624781f08a3b107c289451798ba31aa289c00d18a9142e1738429825e412c1ab407188522ab2006c083091a123c00683dd0d8e45bc29183c7078a01ec038850b19f233cc1d48cef0dce19942b8450b8a1612342478523078a006c009916f078e020c66083a90dce19946b980bb00f23082285d16f078e1b1c04181a903320684247806d0192142c33286e7075235940608d3b02f2059c4b289610a6a0fbc4b3450b818235ca284c98b2081129620f8d6e8937107c5d244438ad6453221fc023021910f602787de885b19946b9442997f6117c60043dd8076020c26784290dce0dfc1ee4429891a00342478523078a008c03d80130d8e00ec04186650d22025c39b826902a604344ca8ca487bb1234006848f0a460f14011807b002645bc1e386c7010606640d08c991aca0f74331868f0e6e09a45dd43dd8076025c0b38d3a87af038408643b187a211aa1d7c6af04990ea6266837e80e300f4660400d801a1064038438f8a36129a0f8c4e709ca046e65784c5198502fe0e0863706b6401c83040bd94c20dfa038c00d0106327c0408071082a3264266803d06fe1b7437483d114660eba038c00d0106123c64d84c5190a0e7460e8415193201c420b8cac80e3132c027820d00620dfc3738659018201c2006c08303320684241848f0ca600346528c9f180e05d465683690102132c05e8c99007a0dfc36e86e70dbe1a4c37486590cca1cf40af811b07621294289851703e2326c262839d190a307402780bf041a18f4820807303e604642da85b90b6e1dcc09741f1995a329464c84cb007a0dfc36e86e9010206640d0817502360f441d6411b82be132c01e837f0dc61d1436e863f06d2301c241848d086e10f46518373203a322c0e9856d023616d42db84a70a260ea439c871703e210b42188057071907c62478be508be2a4a0afc48f09ce139464284c51935046e2b6859301b3179464940bd8816328c21b81a90332123424783970742326c60e80c9133d003620e84430ca6020c207800d06ca133401e80d9017a361c6c8856b06fe1b7408d84a7039a331208dc48f09ce139467084c51ae102f601e8083099a0d942078483091e02041ee8c151b36057c3bd80bd0dba1b9c36f863f0d261ba432c86650e7a0ec41d780bf087a10a408d8d75098a338c273804f1a2207c4883850d0a1616ac2a181150b6e10fa08dc4e500a20f5c08d838e8853084c66343dd807a3f1c1c3c6f306fd057e04184cd081e310c1ce837f1aea1b743748d8c81b3103c06c8d870a3633da08dc50d00e616d42db8b1f21ed02f601e84cd06fe1b9c33280bc81b3128c24d84430ca6003401e8083099a120c247837f0dba1c2408d8c131b2210a462083871a020ffc201800b001203641ee850917ce338205ec0bd012502fe01e815f017e0242284c6dd0d2600f41068d1103e214a41df80a921c50f76246848f0d650e1e609803d099a0dfc36f873d0dba1a4c31f849b0906123c2e4843b070e36bc6b884c519c2013c1068d1103e2441c2868cfb0a1616ac2a181150b6e02f405f8ffa870f1724609803d099a0dfc36e86e7094a0d9424183dd0a3a0e1c03f85088a3b0f345e44387891e0ff41c3800f1ae2013c2628ce08a1315146098483079a2f6c2da85b70a3a1d0a1eec5450876172401e84cd06fe1b8c3a286e70cca1b74384863f094611742c985b50b6e1ce437f850907ba335c2158c4a8a13028c28444298ca6046c6c88c130886003401e8083099a0dfc37187450dba1c2431f84a50946126c1b2848300da1a0c2e4843b073a35c460c854518960ff4214842b014e0f34653845d0b2616dc39c8cd78922063a653c48314262f6c2dc85b702621dce33b87729897128c24d9162870f0ff41c3863c8a1300f422f850898330e746b8806d1826120c2478389071a10ac02a83cd177e28342488b5f02591a0e01e84cd06fe1b8c39387450dce199436e8709091a123c68084031a1e002c06586830d670f345de4683808a123435985b91a5a0a4c1e6810d17a2) (ReplayFast.packedGroup 6 0xa8a67ecff3026533de2318331184533d6129904e99df066c1664ce9822a0aca219c5a90865339e3a9875a99c704540974ce180860dfa66cc0dd0245335e2d582e30b7d2d7e5af812e99ab039c0d54cd19fb604ca657c167000132a631781331fb616ea653c4e922d1327e7eb90fa992306cc643c3310ee91c6e38d86d282ff00ec0bf8d7298f700ec000817f8d16078209ac5c10ec219d4098c13502fe04c20c1c18302d531d635d82b2969f2d3c4c483f116b125de3188c6492e725dc4b98c6f87de25d2503c2f7140d31960dc90a498bb01a48074c5b83720d5c62acc710b7d312e312858f0b75310e02f805d05991bbe2e286848d2f1a5c3778ff8988303841314c23a0c2401c3904099827236c204ac0e5080d000604c8001012930662d385be8e971d743a54c15838605ca609d16b06fd304606885028d3f15cc34f4c0b84ea3242603c4cb2299301603f85708e9b00fc3a64bfb842a452a5f3c1b521f120ee1a7883a8fcf13ac3f34729836a1ca2089c4cf02250c7601f831c977700e48b04b1f807a0dfa549c34722a51dfe317877e946708346884a29808632a2189c32b062528660d990908ed707443b547218c6e1c82029c05319cd267e4cf8a1911920c8c4154a19864a0cc4404499f9162239c195880c932b13341bd498b95da0fc4578489b8386226a421c3b701660f9a3f4c4eb09da1882159c5ab05651f9e28f84d7098d1f7e1358207040634c23bdc57f04c91dce24780af03551d0e0dc812e8e53117c24946ff8fce1fa426346bd86420c8c52e46b38aa2131a341c48d218d19a60e190208ca70714806464195260fbc54e45c9836a05aa2c9c62f01d115e639a86d92005140e2b6824e89430a4413e8cb4893f117450c449d81a60344689449b891a15e4203415789fe147420d81571982133c2068d5f01a600fc63591571a7510be2bd85a283c700fc7f181e287b713fc03683a482af13fc26683db02ae10bc1088cbd18b2003401c816101a60a0483c4495a06a03f2217c15707b61724266804101a60dfc373866f0d220c7465e8c59050244f20abc4ff085e107c2898041099a0dfc37386910cde0f6c0298157092a056c6bb449581a6010462c8cbd02b644f2217ccb909fe31840068039099a0f6c06991571a450f6e266840d09fe31d4006803906fe1b9c34883da87bb1c4c3ac43db89fe0034266840d198e31946a0431d850a078a0abc29502ad0ad666481651979056e0ad8cb50516341a0adc27904ea32f20abc615034215ec15b831f04c1014e27f8053001a316a029c15b19ba055c266837f056a33940298ce3082e33a4373866f18b6458466d42b582b633740ab84cd06fe1b9c3328c5b02c644ac668415b80a6338c20d841519ca03bc08d815b19c2057e1c0916e82b7123424783d1086e43f45de405380a6102c66e405382360d9c266815706fe1b8c3a286e70cde1b74357848d06e6407466a81d307f6056c6058483081210346728ce904fa15b4029415b891a034c0688ce322ee33520abc043195d049e019912c8237049c08d411d8c2a0684246848f063e148c13280230789014e394906b06fa1664127815702b6014c231811c8237123c08d412789fe057c09341f1891e31ea0afc3db03e21a0c01a8213099e123c1ee81e30d0e1a3c34686af0e1219b437287452296449407e84950b6a049426282b502be0c74320849b085e35842068ba48937210c3bd840b1aa110be7f0842e863b15cc127840121f616b488e42b5891e13140f88683230e0adc320831d06d61dec6a8841b174a0ad42cc840308c210546bd43db81a603441ed86410b0a057a24accdf03e21a0c1098035099e078c34786e506fe0e5c66e43dd8516123c35941f1873a34fc1ce8593198607c425a84ff099e0f741ed8443807e455a1edc48d0196034c2038640856b12342b5856d0c8240740af41f1a312330c0f8815f093a16d48c48cdf09fe0ad41ed82870936144a15ac59323120ad46a881f102be12742da8211099e461c320803b03c61a343a2841b08862e9215ac1f102be12742da8211099e456a0f8d18919be017c0d2861b048a07c416481fe83e3462466f9053212e330c0f8803f04f2133c1118cdf0b2633d403f81e50d0e1a74357821f0946262a0f8c4ff024f00342c940a389fe137c27384e50146049c3419189092a144c0f882b502be09ec24d42b589fe137c27384e5024e1a0c8c484950a2612742da82b5093512768c486fe892b139c27281270d06028c26f8cdf03e20f6e13c828502be19a42da4127892a049c643803703e2084c853865282bf123c0af42b581460a1c0f8412789fe0ad41cb84e509ce049c20d8ba4824f028c272828f1a7d028e27284e709fe028c64383a10d06049c15ac41d0a25049e01984e509ce028c643840b0c82139c27280a3190e0e5c69f8127174a125415a841514510ad60b285e507b5049e051841b190d044e10981e281471dcc02084e509ce044c16787df09c6125424e849f0942137c241848f0a062e941bf86dd0dce1c2433786bd098a409c1ce804d0d060ad466a9187052a1904069840308020df407e863d0276045c21981270e86028c83e46bd8ee6010424a811309ca139c2818ba506fe1b7435782cf09c6127426f8cdf1316414c34182b51a1a15ec14a8263003a07fa15ac04106fe1b7438486af01a2)))) (q (q (ReplayFast.packedGroup 6 0xbcc7914c5598aa0d6a73ac195033a305485881050159055e0778e7481ff055c04140f981fe000c07c51a5839a0814027919f8c2e07727bcc0d301a23de28bdc325146d3cd61b78f34a1f329ec5bb832b175142a651c8aeb06562b42847c32515592e465c8908e976f18cc3148bb697ef2fdc60084611549417631790a8975f18b45d74ce985c633a2089c035022534562e88d1498bb13ec62e43d989160f62088c11502213cd627984c6970b467c79a8b8517413cd617982f713fd33563178492871f16841c7917a973f082c1088ebe971f3cd47c782071dd12e161788a16871f09041c74ad395a628ea5bdcb9f170a0c8c5464ad395a60c8c56e461d80be46721c7c23d071d13d670981611ca5137e26a915a871f1684309860d0a6e08dc2fd8b7b234a075c1c785c104ae0c121c7c61309ea08dc5bd8077018e01d4062860d0bf646748d290f9235a0a4c82e8bc319aa116c29d83a30742147c16782690c3e187429f855b1fb6137c8928267057246ac0d5840901162e3c7d484d106ca2db41bb8ef51d923bcc36e856b03a20e3a8d6c14b063d3ea67d48f45040e3bea8d5cb8f23533ce477782071f35469620c82a2a3433ed41038f4c9ca7397c73982071d55393e7188e1f040e394a709ce291c26081c7274fb99f723c4c1038f509cef3d2478182071f612e3e80e80bf15160c8c8d08b8e89eb090427a4dad85e628b26d2cda51b5a059c10991a69b5b46646d68e2f02c239a41028e76a3431d3c2838b869e9f0c8c5c14dd99bb2469410982051e9d1d3e3a7918889eb13d42d0917b8c2618348bd516b84a615323f3c10b009513d611b8b7b0a6e147c11e84f50fce45a430c8555060a0b3412b81d7098d1f9e3f385a10c26183420a85faa24b2bb457944f58a6e184c30c81d509ea46840fd9125056e1674205858695db2bc41f78aec8e9f1d3c8b54a0f810e283a6eccdd91b96081c6fd4e2f9c3a08147174db3838e0d826d4cda9040e36ca8d3ce1d041a38228d2cf11041a3afa6e6cdcd06090df6268837ca347134478a51a189ea143c8d0519f93a22bd417a8adc9e173c2c1068eba9bb70a946e6c2b70545361e8cf8d871b9a36fc1058dc29b0f361c10882031bb5361e6c38deaa33f467c10a8209041e3b028d0c1fd0749467e8cf8eb5041a3baa8cfc213040a3cda8cec4f5201d424627a822f201d361e1038dd28fcf147c7ed855b21221f9c6c3519b8ad616628ccd1991be637141038dd4a333466477c820d1d6d466610282131e853c8e2838c709da73b4c10682131d613b4e76982051e4543e60eb90f89fcf01047f3513380fe44ca8cbcefd08d63ae28cac4d502fd40860438c0a97872f0c835902098e318c4638835aa32707048c8c1b90fd9463609d845f0b91462e267817ea31318d41ad517f89aa44428bdc5fb22df1064152474b8e9615828b5c6350ac1420e31a85610e9e420a8b4c193034603225e1d06b037206cc4df4b9197220c941988a7097232e441918aa88cfb171c09c867d0bd92e565e18bde94eb2e54192833114e92e5655783231729459626d842e98e331c42de516380b207ca668c11719a203a28b0c10902f5455e0848d769353117c4d44fc98c4a3f228a9c4890b523fea8a8c4631b613f2e7e58314a29b16741514a83864e0ca4541495d865a0c844ae50a98c6242a28a5c4cd222144f663880e8a25b147c29e4f6d9d1a3db413c8ee0a24b147c88fc537098d44763a985e6a1f333540164ff384a63fcc16f50e387ea2e7a863c39300d542fe0bc841902e542c60808172a15318945d950a788c6346a852c2531911335630f861d01c63352848c4b9097e156a5bdc36f16f5423e53e8b7906562eca83dd07b152241f61928a6ca0f733dc1918b88a00f184c306846f22f5365e3498a3296f70dc46cb8b39815e0f9a53fd00716722dec1938a7e975f18bc3188bae97870fbc5e14c5b8c62316a83cc2ef0c0141ae0e081b5037626e2531ca5b14ba11745314f7184ea3dc2829cbb714fe0cac5bd502b9f063a3413e8f6c94ef0c84196832f14ed408650281af14f910a608b8428a03b2e7c5ce83ef172d40465b0833114bd2c662308bd09497292c1988b18a00f401c52f83231661401e196832114e5365e25b8d969317262c4b845fd8b5217f27f9c19b05913f2e7e5910c9fdf043c1664b4388ba2d0a7f1c45f027636c2687c4631a1e2f9a591c5a9022e2c8c2df4fe188b6109a7edc4b50976156a0c1c0f5065a06bc1ab86d50dae19cc33d81829faf0b9c3224da382722a4a090c2c9058e048480746b38c5203d423186b298eb31d433f4d9d8e5e124a6c7c6130c3209746c782cc9a3b0bd44d7858f1a39180631281b50c01365e25e855a9b2341ec2494d8f83360b7a6c6c405076611426c3c4f3074935fe12982de9aef11ec0bd4d7183aa075c163460186661802359c1af09261cbc39686730cf2060e0c1812e8c03118c2c78601092517f688b85c706561da42f544eb89d6143a2e0c5550d6510a60dc80f5065a10a22dec5c10bfa16f26b4c5a90b7d1806397872d0eba1d4c2dd8601208935867f98bfe9a8f171409d85eb0cfb19f40b54d2d822e319268dd0bf2219341e3ae87530b1e341a68ac477211d344e59185ba9a2306bc3128463217e17ba687d0110925341e2f486010b75341603083e68b4f17142d34cff84a6) (q (ReplayFast.packedGroup 6 0x1a3c3368bbb192a0c0413482931a4a09ac101868d0e8a1a1c34e856b09a60dac68c81cf05ba01f425381ef043d01f61a7834904362aca001d139069a0d2c0018d0901d6356c1b58cbf0ebe00ec68c830104d209ac0e78c0f067e349410181dd0d0e1a3c346869d0cc61b2410e8221044e089428c80d703da0ab4155864900fa032c133857b1ad604640ae818f0e720d4c2f0833682330cec04783350bc206f47fd40d7997e09ac692820306960d345644003860209a465f826b000644e469282030552077c24b849880070c041348cbf04d61a1c34e86af0006349408c80d709460944126800b03d20872001c2a9075e000c12540d78d0e046424b80d682331abc34e830104d240fc1108c5700160a64380825081af0b3c34386af0d3a0c041348c0f04d60d2c19f83490946145428c8251049a002c08c80d101ae0abc10e822515a214a44e681b921c114a61a4834b15a2319c65f8c0f04d60cfc2948ad7048203044b645298c6a1ce40c781b90a510b7619282dd0b291c9601c8161012d1c161958b748e0315b46b5465f8daa1d7438a867305ea0fd43178433022e35a42c991bb17fe132c028873a8c870ddc8348c0681ab0354664444394c20de20afc1d100fe18f206ac0d5188e057c1d1870488230fd457d415f82be359420884d30836367a208cc7902be3594208841d1949104638084431a85057e63c803b09aa443a06acc790822367c06a815f1b1506a6060817e82bf06a40af8d64835333e403f84d300761c9a06ac4111b3e134c63c803b091e0204321820519ca13146bd80d50e4e359206ac06d18f206a40cc848f018203241e880d48c87020401d81e10d1e198c7f844118822123c0278051143d104663c8cf900fe1d446b284111b2a0dac32187010e49190e01d81cd0c86197c7f8475180761354393c37b0dce19947f84725884a3292386cb1f20d2466a383c4d30eaa466a380c0d301a21c02382c0830426081c62380ff1b3e1c141488b6d07423592382c00d18f11c0668b91871b291be631582e90eea1b5468386d2880715ac20146f789ba44d2376c9d9148a03d4562460588c606d48044557869e155c310418d831a2f920a4c14d0291114e26d853c831b18142448485090e2fc40c68bc9076610342294605882e06322ffc2cf201915de1e4846488cf0dc426d8d48829305240164465a366131a22cc5d108b1115e1f283e70c26115a229c45108a6184c86243ff829e42821c3ccd70ea233a20c6c489090a0e1c5108bf3091212140c682f716010636244848507fe2eac0c6823d134a01bc58043ff8c0a06042ff82f518a90fe605783ea831b18140c0818d0bfe3f721c5c23718b90e1e62686f707f20f341c5838718d2355c38286f90e1e0ffc2048d5c870f313437b83f9079a0e2c26583770dba1c241ff8387081231ca1c3c387081236121fccc4d0716132c243848507920fe41bb86dd0dc618fc3938cab08ca35e4636846702ce34f2232c38b09960ddc36f8703079211941ce870c88cb12141c584cb06ee1b8c393848708ca179463184cb0aee03041ce8c3087f30e2c62686f70792121c2428c691ac61bb46a7839d186e0fe438087070e121c9c1ff846718fe3572376ccab0dda1c9c64b81671a711bde62683cb078e1bda386cc7707f2311237bc6f707150fe6245848507f11bde2438485083a102c37b870d07fe31cc6c98d8519421c140b186f90e4e119a37bc487090a1c9437b8c7718a6119c0b28c628def1c9437b8487090a1c146c48d8d193935b6290852308a1352629184c687f303041fc4387807a0e1c3824ccd80761d5a64bc487090a119a63fc163081e325a63ac487091212145f84be5891612242428be4989b12242428bc88e0b122c24390368aef122c24283f90aee0dda1ffc56b090e12241ff438b871635b46668da10e0a1c0431f8c7e8e0b1c14626848b090a31d2666c38b073e35b2655c48b09124502382c38b074235b21c5c38b21e633321c5c48b09121b74373863f0d221c146d0839b07460e2a382c48b091233343828c4d073a3602382c7051956044c1458d48a06f02041d64d8d82c6119a6c0d1411b0131fe24483a1072e31348948d80969b18fc894438b989a3604028838a8e0b1c146668b4d189a122c24290f30dbe1c0c63ac3f9018231fa5a6c045199a122c24290f30dba1b7c31f870307f202ec03c848b09120134030838b1b011c1620e8d6c8a53081401a8528849f15cc12743bf89ce013c36e83bf0d26436a1d7c2030552077424c868709460eba067c3f507e62d32066c0cf019a034463a46e18a4e427a2c0c1b700de463a2bec5810afa18822bbc7050dc115d62bb85750c4134ae0de8631227a0d6a2eac5d51b1915be05490368abf0cc48c644398c6e07041ad86d50eba16a42df811720960bd42d48637038212141a083ef0abe02fc1ad86d50da219cc38a86850e8610cc87b856f0872034c0288d2aa0970bd4825473b8daa1c5421983f11afa1cec3b251bfa17604ba8ddc2f12375447e295911ea37b0e1487551bb80de412e5ff904b200510ce08b8432a373412c8c451b785ea400a8dac549068e121c36a86d70da21c545498685088a10c28d9c025078543461a6830505b61f7c65b42d185a243428d8c523078946be27b8620a35b0754119512f89160d1c2a4912f045546ae2a186849e47) (ReplayFast.packedGroup 6 0x1faa0aac37106e620a419884630bfe170c2e28451125504961ec890f082e18a42c4837106e608042288c37024a0c0483590610e5e1cb439a875d0ea61b640aa882912560cc42f5415582aa1f341f682f50b7505561988c870bd60bd43f541258b1218a43f281bb09261cbc3ae88370b12323c3f2862902aa08f482b81250a9e1e64418809f068e36c22a7d057024a06ec249872f0ce6153c43d879d05ee01bc099454f868e06ec249872f0eba162482b81251b62026c04f80a90f8a1ec417b85bd0a9e141c3e0412584d20db40928df716da372a100c5890b8608048678c370bfe213c3e68c7d86620c043f2c23d0f220fc41fa87e5176a1fca427c5c30c5216240dd8c7e906f20a41f685bb05ee1fea1f6c5a91031080630985c30c5212141b78371026e06741f6820108c61f3441487ff103220540dd8347022e16a463e4201832218242e185890bfe0804180906106621cbc3e6882910321d7417a85928403008425b900d05f6080411e823f20ae402c6ec87990ff6213c1958836909f0dc41b983ff07ea213a63ec54918f9323e1b883730bfe170c2e284511256207468887ea921f0f6420b80ef02f50f6620b916107b11816837891287b3107c1ec45ff8c0a40240dd87cc87b318a41b7837106e617fc74d8e99191e3a7474f846317e61f348678451037604dc0ce85c30c260fb440c83d9102917fe2c482690bfe243a63fc493223a1cb2487cc3706da3aa45b68e668bff18a41b8837307fe433c22881910c1217fc19583250f9a20a440c8301022e06ec2d4900d059e344a2ffc629118e1f6c40588b90b52045c0dd83311a2617fc18047c98f9223544874c7987ca1f9263bc23d060131ce2e385c5117931b61a083470f5221d2634c5410a86319e48388d910e92196050809f10c9318e631847b08fa2402631c81308f220b22f5c5c50c5617aa110c0810a360882607c341068e1ea442c46c58d8a0c4a5a6c693101d191e32383769667050c18c4a77839a00ec04090b291d32ccc53b48e58c523f8a470c09f01521e8446a888a91bb2d3436e48d389aa0782432c86911b223b222cc4591249203e274916288ff0d141a3885c86032374432880f11d200ac01080270032235446988e1060111ce239802706da11fc125447388e6303a46ac36f06e22ce2467c46f181d21963d48243101e23a401080190056009c298830088b30dc41b98458901f233c432880f11670db41b8847b0799219646e8c6311ca189446a87a910ca0d1c1b88373090a06d423184930e561cc439c91171165318e3d4886506de0dc429f854907ca234a5dac36f06e22ed261bcbf3186e20b262bc2eb05de214a470c53107de23823d4c2370f512eae2388baa98ab1d5439d4c53a34e084c7174c4d822e245a624c7390b521ed2623c191201931160e28360909f213c494893308ba37623d4c2350f5130de49d845f125d30d63168c318a0e1602607c37106e645625f9cbf308c2118c4924bf39042117440e48d58b5223523d4c2390f512f9608484268f53236446988e107e61ea246cc55917c922ce45985c507fe23625f2c36f06e202e41f6454f86de0dc42a783ec977703bc8df4bb58a9e0f925d5c145219d1c36268870c8d7f06ec7e486bf19d128ee51d8af096670cc43244a778c9229dc5994b9385ee0bcc5054b7f96fe0a3439d4b7f96fe39ac13b8e5896ff09d41478ede96d717dc2f9862095ef0f2434c4a3b947633dc57b4b0384a60c1a57ec14b01192b26192910c94e7022c1e2444f889e109a376cb131616276458186ed1449147e28f85210c4129ae08a82e317fd29868b6848094a30bbc55e4a318a7214b42634a2185320c1a50fc62908c63f2a50bd053142e29cc1988b92942f0c8c84744ab89562daa50acafd07e22c2a058c34f0162022c0d54a0d86662dfa503c03d099a139c60947e3879244d224ac0d109291f862fc84528b5b045c67e843288830bdc08b8d61086510c61d385ad213a10c41c2844107da14fc34247758bce1d263a485608ebf41dc07c45098a1226523aac27b051a0a44742473b8e7609e41458f768e773a8c1398e8a8e0304546248ce88d830c8c842468182720cac0b6464994a229dc5418a6a8ae302042b845e18176090a2cac57f04cd14a6256853c8a333f148c2451589aa2c7a251c345022a1a0224cca13142a28321d7c5af05960b3412b830686a7082410685be867f013c2668cfa8677051423b8178866f0a4c1834301919e233401642f98fc61f8401642dd85ba3f5c50b42dd85d20bd44f242ad826206e485d424f81b6093a155c6190c3a0b2a14bc5230785093666c81aa812300f41bf8a610121092e8d883cc843f13542678f8a843b13348d141ef80760794345808e83db135c0ae853c817b02f400041df85e6281a0e7ca3105e22ed20aec4b30956143a08cc4b90962143a06bc255058901f685c8172800734dc678830104d232fc13581cf06960d34001830b1a1203ac3af8d5b1a3200ec1b5807d1ad6457c14b8d25192a080c06981dd234a1a1c61a863d00b20e746a6407d80060c2c684875f197e00ec1a6834b01d6356c180826904d6134c3ab856b0d0e1a3c34686930cda1d143608bbb192a0a4c692820300fa035c2dc8d6707460e6c61a8d4d09d2436a06bcd2105f101f665f8003061634243af834d069603ac6ad803b0eae))) (q (ReplayFast.packedGroup 6 0x62c4144183898212bc00785a3030a05b419986b3126e00640158153021a03d4199858f1d4505b60b6885305de1f42074c18501d23efc3d487d505de21ea074c185098212bc00785a301d21fd443d87a90c56060a0c5cbab125624dc22e8c2281d3061426084af001e168c312858f03160cbc1b185a901d234743b186d90e421fba1b1c4c1095e12f425b86ff04770cbc0dc86f88317163c312836d06e61ea43ea887510da06ec83c906f0ffe03bc434847b084d061600787d704761ea442c81850fae0d8c32286250f06303c44981bb111a045c47083ab111e11747f184930e5e1cc433987150eba062a1d5cc0f06e20dcc1ff8bab1106200c09c915086c70dc41b985c70b8a220c1ff888e8477003c32282f5112615e411d418b890a18941b185a9022e164c51290f71ad21ce45ff858d0b16062a11dd06108ba33dc4478bab1005060e4d786d70e62060c4148bab126e2264495418380560db400c837302a6060c0868fe0830f130425784bd096e16a437f418582da315c419416d82661fd417687d682670bac17b8644824b320450c411184a60a6a053cbb51029003e00788f7001e029c459882081e711ec47b40f18c4e189449f40a7801e24ec00787ef126e23dc09987bd014e21d446a89070152152408840a782661ef431281af189a1e341b1837106e623643d4890706620bd4092848b0daa1b5c36886730cf61b3c3a180f101e608ec4998c6902220614053865b02da24941ff88c1013a445a0b6c4611fb2442c0b64133989a0db41b780850222180c6348933176a241c2a488750f520cc417a8c5b07b625da092c2f51921044631281af189a31b41b883730222249423690cf08a204dc2e19153122d044631281af189a31b424385c50276063c39c809d8b52245a042c0a1013e319a007c18707b204cc2318629036a124c39686790e561b0c0a98125090a09a41b1837106e6003c04287a9060202743c3886911e60d1c1ff88b70656171c3408313062a04e40ab85ff007215b410c81110c9a219411e87ac813b118c31481b509261cac3618153090a09a41b1809d12561e2c4388347075603bc079840118e622f41958313062a04e42ff856d04320444326823d013e1ee2200c4630c5206d4249872f0eba1aec339829f115243bc5358cd7041a211a14fc2fb04a60a7a1d5c46302d62894489416b85ee211a0abc32b1b7502762318629036a124c396867906da0dc41b983ff08da109c867845101de04dc0c8860902d60cac45c900d059e2892042c4630c5206d4249872d0cf20db41b8837319ee0bd447e892b07fe11b44638157084d003e2318629036a124c39a86d9001e2864180400f86a21ea41d580ef01e603c423185c50c5206d4249872b0e3204ec2238fd90e5e1c5424283630802100c253847f08ae026c0c48085013e028404e878110ba21ac00786bf08621c4489144a788c618a40da84930e561b0c11f82fb053e0914129831307ea231222bc1b508c618a42498735090a128c23f8db1022e2292201c3510f52100c11e879c8807118c3148347080636c408b823d0f69100e054809b06de0dc411e83e70f6110061a887a910f60d1c200809f047a1f12200cdb1022e24721d5c4630c5206d4249872d0cf2157c18083ab047a1f141fa823f127d0eae3148463027606d4249872d0cf2157c3d485c506020eac0b4872f0ce608fc1e98117018204b21e9c3f512350eae1d5823d047e1f021d5c62909261cc4242823d0f3a0d1c2a18c48830f0f6409984630c5206d4249872d0cf204940158021004e006417c83d30fd6171409d81870f220eac2af8c7687570eac1988c76875718a40da83ab1a1d0f4e1b6837106e60ffc23687db084e0cac09c80ef02d5061e2318629036a124c39686790b8a061c1d5855f06020fd411f87f28757118c31481b509261cb43a981610bd9061e3148c7d20c904ce092802b0042009c1b6801906e604cc3e68109084e11ec17c4133824a0db41b9813310520424213847b11f904ce0dd83d90c520494242836d06de0dc41b981330ce219cc389872f0926116c213810907da2fcc1ff84571016205488b83d308662062099c3d9024a09a41b683730f921fec084842708b611ec23881330b5223c2099c7870c5206ec249872f0eba16ec2c6858b0b7e1c541b18133030e2ffc097818b21ee23c20c5c03309c2034c7f486670c7e1c2425384010a8a36bc2194187822e23c2099c6290376124c397875d0b7e16ec39587190e2a1cc424281870dde0eac099818b022e100a377c1bb0c52124c3958485025e28940c584038dde244a0c3d0f71226171481281870e710eae019858b0e5e1c54398836306da0dc40698fe90cce19ac31f87090dc6100c20089950b8a10cc39c80511b5e354c1d5863c8ff706ec314836d06de0dcc1f68819022e2ffc097806d0fcb03bc213845b09261cbc3ae91030b7d1f2609282f70ff60db41b98109084e11ec41f43d987b2318c1b883730f9204ec09c892f07fe232a3e4c7f70376251c31783d908b6124c39a86d90e561fdc1008947037612142a7887f236e1ea22a7c3470c9a027c05487c887b30db41b883d8824b0db41b88125082e0f661e689008403045c49041558b262482092c58906da0dc44878417024a1ea40aa8201079a204a100c37106e60cc467b84630bfe0bd42e185c508a2) (q (ReplayFast.packedGroup 6 0x21bc1ee83d2824b0614431887706de21f42c4863501e6217c2e383db02490f763b886d914310f6e231887287b3130c25885a287a711842f543ab830a218c4d787d286e7075c599437185ca20ba1b7c53b10cd080603c9198830b0614100436d80f2143c8cc436383ae12c425c8f750aca143a1a0c1932019061641787d310f2061442f81d7003e005c11e823f0f3601e443b811900de141c180cde10616378a159c29d10ad08ee0eb81090545080611e882f003e12c40ea84b9002e01e48cc823f0a1d061610081d70632064418d8609201a0b3c59987fd030a21f411d85890546061e0c388728477075c59987fd0fa607540c2887d10f220bc079886f08c2007c00b823d047e1e6c03c8877023201bc2838dd9082e37fa100c1d716661ff426184b110ae153418c887d032206740d08333040208ec2d1829f83ae1cec77d423b8692005c32542179e8a3bec1028df48403215c0c5c58f10f103ce0a780f282af0cc423181b502ae157c2e4885f10de04dc079418781de061c39a81b51f9221e20c3c1b50db219dc648886305f6216c67187d2830b075c2a64183836a3f220c0c6110c16311c16f416da11a01b410b416b8b56045433986bb0eba04bc67485bb01de43d20b4cb9517b505566b483dd086504ee020917106fd04c61978a90825b0cac59e40f383ae176c16f40f188c617b2074c4d70a79029e0dc91b90e850286268837e813b070c85f409b838e4032042c6e9141d009e30985fa804318442fd401983724622007c019126e003c00c802112161f141fa8bb5127d008600c800f0f8a0fc449b400f803224dc00c800f06de0dc459c890b07de24fc29888fc80330064007853b11e100660078019004e003c467836d06e6045c01085a1010a20740d7809b0ce21cac04e842701de05ac097409d919e116c66a89248137003c4678027010a20740d78021022e122435c87130136027448188d910e20d1c3268137027222f467a904f1152091417182b2813b233c49288cf07de23cc2988928813710cc00788cf010a026c1b7837107aa0f9c4814085801e008401380a101d2029c04e85a1022e0db41b980850ce204b4077842708f223da042c09d022e12244108c6d0f7a04ec042864c81d3028405387bd00de212a053c0a1001e045c2d480f118ee18c40dc88d5120e08dc43a91b506b5028600780210b42045c01385a906da0dbc1b9862f0376028446a80a701d203c43f2812e81e30b3c17a8db3060103a60368bff059e36cc3bc40a7837618bc08b84890ce219cc389872f21ee10cc66a8729087603a440a83d50cfd02860108027001e028407780a70f2a0fd440985311049029e0dd862f022e04ec394845f0e5e1cb43398679025e04b40b482f701821e62050c1bb0c5e168408b848906da0dcc213845b08f2335439787350e2a10cc050813b014e0dbc1b8809b07aa0f9c47640a18e5e1aec395879501d203c432680a1013e205446c87fe81e304dc09e880b209e33d41228ce9100d03a61a083470f521ffa053cfe309460d041a183470f520c04430829f10b900ae26589eb0ec90086010800f11260dbc1b880e90f422ce444583ef014d009e010800f004e224c01587a101d30fd4053c8890a62225a015c36f06e22ce42398888804f11f41b683730b422f92010c0a7001e00660158021004e006429d82f8814f045c17785a9001e029c1808631037210a4074908705de19cc3ae812f051e16ea074c1b90c620bbc1b6837306ae142c36a86d701de1d7439885bb0b12109c22d847d20c22082053c00f014e11f40bd800f014e11f4134841f098200ac31c85fb0ba609943088c4506a21ea48318518814f003c11e80e901ea1e5441080f507ea0fc4053882481d308f404e8269003200ac086811705de12241b68373025e19cc33a872f0ec203a466a859308b6162421340e9847a02744108c6d0f7a02145af81370276116204ec1af036e1e52007c09d1276003c26084af0b4602744a380e901e6116c44f87f71242122407883510f5221fc1a382ef040218bc0dd84930e5e1cac33987150a9e04bc87b80f5105a2eac497823f088a46ac4a140f3913e1fdc1a887a900560db400c8373084e03bc08681c5047e2eac49782ef040203cc338812f037624ea079c87f1286150c316848701e20d1c34285cb208e232a078c5a9124103a604e800f113e251c3fb82ef0402130425785a306da0dcc1808631037203a45dd842681d306e4177820108b624ec6118cd50e5e19cc3ae812f051e055204ec0e9030a003c0b6809d0fea1fbc0c38c4b0eb218941a3836f06e2121430087cd17561fac2e286850a7e152463c409d801e06140b684c1095e168c1b6836f06e6060c0c5830101e218942c7809d037603cc5d58181084e03bc302906f08ba124c7db8fb30e5e19cc3ae81310b7a23744ca4181847e06ec2c7862508b6124c397875d0b2608f41e987b481e71894015836d00320dcc08683ed084e312c22d89ee813b060c410818501d2060c0c5830101e21894007816d068e2eac11d854301e6060404e89250b4e312a11dc23f126503ce0c58301030a060c078858f0c4a003c0b684c1095e168c079836d06e6109c077809d189a344a078c829038a08fc0788937037608ec19488c7028642fa11dcbab12561174249872d0ea643620c5c183001e06140b6832f0476) (ReplayFast.packedGroup 6 0x22c446d8313062a118c5f382190b923f6417e803901a2235c121853d11be02ec1f78d7311a2196c1d9863d03d63cf214fc67b03ae2864369875306e222fc23185c901de17bc2c482a311021d5414f8ed686e32864369875306260c542e3862b01e6118c42485e901e6118c47a81b3024a14d41b88931044e420c283893486e3075475b8f3d04f60f1c5b68f3886ab189c1ff42fd82d6088629a88cc826f07542b28535233220f2079ca190da61d4c3158ac8812705ac0028153133e024c0b588e7159624e2049c855012624e422f892d11fe03cc48683f107de1f1c120894081e70ecc7798205040e37bc1d18fa2812707540b588e71e7a24e4092845f210224b436888ff0d4a0ecc2b7890c800b05ac09281d701e60c6c18c83710b8604dc0a1822111ce2154457892d10560b640f4800505fa024c22442fd8e3a1aec87d891e8127117c49c40058612088442a8371115e0e9c09281e902d607540028f191d6e389c81c8b2901250016110885506e222bc0eb8319028620ac1d3812503d205ac47380f303aa0cb40028eb11c42059c0498f210cc61004347901b1e350016110816b11ce075c18c814310560cb444e830910aa0dc445783a7024a07a416c81d52072146c04386a30cc6001417e80931c4638947188c0b0532380a049c03b012623fa17ec1d51c123ad4761816105323952002c30920721a7434386a10d6a08840b588e703ae0c640a1882b065a227442a8371115e04940f481d50b120a8c0028e0902ce10641e9400583ae07543ab80050076388a110c16b03ae0c640a182fd06aa0dc41b98221101a0b6409280f3103607a409b831b0b860c241ee83a7103e1174399871b21150f76406832f1002075c0ea83dd1c12388c7108e2b07da389428d80870d421a7460586b50d0e380c14c8e31000a1d5a1eec80d065e049440d81d703aa0f74201803b08423c74795807f207e125c2a3869f03de112c3bb86ad0e45108601d81d5207202042108f2108023c6c8a2901a8843206c261802903aa10dc2038f1e8807075475890391d750f7640d84c300520754351866307ba10042018ebf1d7610dc2038ebc880700ec049881087bb1a7434386a30cc612c425f81d507ba00ec80d873701263d2c2b2853c87bb075475883dd1d7110061e5848087bb00f48954221824a05ac0eb831902860bf41aa837106e607a418d85c301e60c240ea833111ae118411083dd08023ac475d8e092072233435183cb0cc63ae401e809288030ccc0eb81d50802388c7108e2b07da146c043869d18161a1c701901b084238a2200c3310666049401d88cd0a6a024c46f86630a86189c34787370eae1dd21f6c1d51c4240e47154093824a088c0ea8535048602ec6b9809301023c721eec00f098612c425f84b90aed088619880f311ae1184199812503ae0c640a1835506e20dcc0f4830903aa3c8475f8e2d16ce01fc01d83d30d0e1a3c34e8663044240fc7ec85470e3e1aa43bb809287a7075475f8e2d0076406c3ab8f49084a3d421b9c8a1066220121aac83906621fe217ec16b024a0d5417e81e907a50d560eb831902860c6c2e1837101e62284453837310090bf60ea837102d60f4c1aa826905a60bf479643d383ae0c640a1831b0b8603cc41c88450ff20dce0d98461215d0d560b581d70632050c1b9880d0c560b641aa86d50d7643ec40b437383aa3adc78c81d70636170c184816b06e63d041e988cd07920f2c79e8f39207240a480d43d3836642ba1b9c0f308c61184491416b847a05aa1b8c1d703aa0c6c18c861119dd05ae1b8823f02d61f1c1fa894082d70f741e9823f06e20dcc3df81bf0802249c07988c302320db40b5832b08b60fb44114401837e12c425c845d0a1e05ae31481d703aa0db46c3816b112a0ca419988c31666208a0b5c2cf05f624f43f888ad02d636721b9c3dd07a60dc409281d507ea10041b68d8706e60bec3d187c30f1e07a4283877e880308fc08c43ff8e9243621f6c1c5216d0f7611f837107b71e5c1fa884c87b3116c22e90b710890f4e00f801700f10eae08b862905ee16a46548bff0bca36421b9c1d70f3e0ca419987a516661e4a180c1d706010dc63dd88490fda01bc11f8939126a21243dd801f002e24c431380790fda06dc08c81d51b0e0b3c2838fdf12290dbe03c84b10972143c1b6c1d52331061600f84b103aa12e400b836c824b049411c8184856718ac88690ad117e03cc491423b8f4e1e941918792830b08ec092818506de0acc48283f30f750dbe09281850f7e24241f8893085670fd41f787ae847708dc092418b98a636a46d34187834608ca0c2c0b90ab246b20abc14504950496092853510cd04961b78125030a218c43e818b0ffa0cc40c3885707561b5c368867b0d8608ec43780f310be0c4c14f815710e50a7e077827d053d08ee0c2886307561b4c3a9833108c217148228878830f21f40c587fd024a075c11d82a3030e0a7211dc18510c61f4c17a8878831704940eb818b059e0acc0c2837110c5062e43e88770476215c0c2886306e6217c19290ab06e6217c2e3818510c60c9431a86d30ea6062c2f4423b847604960c2886306de21f40928331064a1ff41b9885e824b21dc1b783d910fa16240c288630c6a04943fe837310be171c2f487710db242ac0eb82cf02120a6a092c36f10fa16240c28863024a))))) (q (q (q (ReplayFast.packedGroup 6 0x1534092834711861efc186830b013e24f438087f0821f043c1594137800a04dc2998144826f043c05281d7000a153445f881f1156236c19381371121051608780a503ae00142a681450452230c45688df064e225409bc2fb026d08a608780a503ae00142a68229049208ec0d983728493049411185e08453043c0a280a503ae00142a6823d04520fd43d14229803e075400b807902320fd43d28797064e361c17d879e828b2034411823d0c661fe43e588270f2630c440b410f800a043c29d8810821f075c002854d014a0c8c0a240a5821e0294002853b114502960b5829f06aa12141108005024a0d1c0eb81d506e23ca418780a50a8608a412490810dae063c08a85330fe1092600f801702da237c11e836f109902960eb81d506e23ca41108311061e049414f8355090a0d1c052824904561aac158818f05fa045411f87dc85631aac354818f0562181a124c005024a027c29d824886e708f44664249919a08f43d540a583ae07541b88f29049208840928219053e0dcc04f80a503aa3adc00281cb0a76389c01d878922850dce840901304550dc609281e906250d560e081bf036a203411e879285fb18bc319893c821f0a7c002810f0a76075c002854d116a04e4408410f85fa0acc08790810da218dc24281b303aa0884092822503ae3ca411480050a9a0d1c45a88ef06221a142d488fa862b1684183410f890a0bf40eb81d5000a04941a3853b119a070484086d50dae1d740c7810f058a0b34167860b0c222b2c22d85fb0b1223bc2c988fa8627001429d883c85fb007c00b823d047e01e408c836d07b6212209bc00503ae04da05ec485024a0d1c0eb81d50c6e420436b86d1031e02f434242d988be1d9a110c221047e088416c8849109a08f41fa879685b3088400f8017047a0bf4498807905b224d408c85071bc10bf611081d7000a153411e82fd11860fd43d242fd803e005c03c84b103aa12e416c8dd11b82377c103850f06010b6625881d50972143c769422184420ace0d988cc844305ac11083230366204214fc1b311e9088676481d51e3212c425c816d036620f4103850f1ec906ce29d800482db14cc002416b83ae00142a681458a7622d209bc5a10539044e30b811281e716a408b8ffa81e312242438910812700d48d24005812600140b5812503960514078883910aa20d417e862b0482171c4268543026e28640d980f30da21b4c841818d0d86445c3a984e30bd2132c159413790aa05ac41c884906e6070485740f388c203ca078c145026e024c002816b0442054c4cf816d048203c445888df0c4e0a7c21a846105b2141c471429f8176236c23181b5143e19f484d913f007210b437e40f181e20a7a159c3690b8e0c4c18a85e90ada146c85a913e853f286436987530da21b0c0d9862b06d204940e588bf12620acc2e38313062a150c84184610bd215b428d913f0a0a140485a40f194321b4c3a9862b01e2118c2e285c7118622ec1f786fb08da3d8a0b6c16b000a08840a9899f028a049447381b302d9088609b8093074e0884415847b1675088609b800502d608844cf829f11620ca48ab8884853f0cbc1928370844304dc0a28093074e00140b5822104020a7c45888bb117e17140e083d9215d0b6609288df11ae150c1aa429f84820a7c8c988db03761f7214fc5c705b2237c46d8627053e346a16cd0af08b62cea110c16b048204940ea880d1012208c2e38543103e0704857908308b613fc1e683a12331051609b816b024a088c6cc4137826e05ac4664137826e12c425f853c826f0014120801f002e0f4c03c8136817b16947f74093800a024c05e814512720c9445f4145817a05ac4cf8125044612c425f822108b60b641219109028a14f41ec83250642455c44e43d99192117445d43d387a623fa110c0bd04420b6629a82d907a70c9445a4221817a05ac0928223048605ac4cf84b1097e14f4100822111920cbc1b8d15711010886192822112590bf642a83251069088631b81c10b96426438c872b092502f60b5899f096212fc47388b10652221405e824122ae14f2100c14508ea442205ec125044608841214093812600140b580bd11ce203445888db04020a7e092822308b6117446b88cd028a14d414f420182d6239c31485c71072049411181d5221a1dbc367909911ae05142388f411dee442410382430aca3e9a05ec0bd040224e216cc53511fd08060e08855024a08040b6c2411282150c8418507128902f60b580930c560dc4369875305fa0dcc09280bd103e070440885351046150c8418507104d02f60b580930c560dc4369875305fa0dcc22d86d50d36075c25884bf03aa3f140bd82010482442429e80bd058a042418340bd828a02ec09281d505b20f4c0f48eb71e7a389c01d83c702da3ce426780bc87a722ac22e88a685b30bc416c87d8840305ac0928223003e075400b82430aca08021b9c12504461fe442483d9107a070c6cc437186b242048c842fd8c56024c00285ed02d6049411185c50b8e22ec4048145116a14d423a829fa212090a049c00502d6054c4cf8093053e04e445890bd117d0a7e0b5800502a6267c049829f0dae1dbc17e429f82d600140a9899f01260a7c36186d10ed20bf650c88b111b6171c31480f0853f1b3c33d816b000a054c4cf8093024a088c25884bf0396075414f87851072) (q (ReplayFast.packedGroup 6 0x354461c803f093a0dac0b2857300b2081407e86670d261abc31e8cf3194e0864128442da1e6010c26f86e70cde1004214849d16dd10a666d820518651006642820518390f76097838108b6320c6608cc7056a034c1abc04101fa40d41bc402380460f740d2861b047a0cdc049c2cd0609008e22d837307ba10041ab8367025e06640d0848d091e092c009807b004605e4207810d04d20a4c0498ccf1982316461084d1080700dc393409396da33746858c391abe036c0494401825e116c246848f008a100403c43dd86e6116c30d81a5084e461c166830306e6116c2139187054509ee246827b22ee0f74651435786e60d5c2018d831986337c6a884d319c21b9c3488125040a10861d18c3c88070d5c097845b091a123c27790270803006c12542e78ad615b41738cc687b704bc22d90fc86af0d5c02943d98bca32f21b9c381025d0d5e097838101060dbc22d833b040e0d5c6b78c6b001a058c0778291084e078c8c3837286af0cec041836f22210cee22d8ccf1982316400680ef0eda109c173d18719690b464b1845d12c906f661489951a1504de04180ff026e26520ddd1771a5d04be22d81bd025e185430785fb0a6612340cc81a1083e05dc1ed83d8825f06f4214845b03320684246848f07fe2f1c19d910902ee03bc20181bb022e0b4409786730daa405481e823f084226bc5e283f113390b4624681bd07fe100c214833b0c1e0b3c1738653084106f622d8199034206f45c182d102f21002168c1a1209106f62148b45091e2efc1688997085a2f242148b4505a2265c5ed85a9091a2f442e58343091e2efc2418549086608fc5ce8321037a0ba4318911306ad0b462468bd10b96123c5df8bc9034a186c1208237047a2f645908b9d15e2150405483210c6a0b9416890ab16e21b4435286c304564354800442d964208e42164433891e10c65df842d87e62f62214c45b033206848be917908010b7616e8ba113fe0bbc59a4425809e046a210cb9b08ba2e8a201c49f1421100624683ff17ba2f442308a8a87ff0fb4548845d15110fb622f846317ad0cee246833b16950f766cd8291198d09ee1ee8cad190609ec64543dd8942347c13c8cce87b70fbc546845f17a50f66246848f177a2efc22f8a8487a705946a043bf809e014408d437381a2342a1b8cb0f0b1e2c321b7c4cb099e333a1b6d1871a150d8e226844e828b1f7c0a24341a1da26dc19289b883030bec0c08ff3059218241a04355a2da099a19dcb4316890c4e52e846116ad0ace08a81170565053e0a785db1afd0c4677d827d1dad0c3e05b802c861b0fcc6374301984e0e3217ec4b909e213bc035802c85f307348cf42b38d2e203a158c4f3235d003e0078a30855f003c88f4149801e052203ec00f00f90a7e00790b88493003c73a4247801e428a11dc00f0dc108a600785c0844f003c44d40ad801e02b2110c00f21e10876007855283d7003c2a541cb801e173a06fc00f01bd07060078fce805b003c01641b3801e131a0d8c3c9077906161b28b1f007a416a0b6c455049505ae01e8378828b09ac665820b196d04fe71282071c8502f60da80bc827b0d44474413784120efa092c04311a5046626a821c81af047c06b410f878e1bda079c637176d03c623685d4816b003c1118125016902f631490a6815f11846a340a5807644ca047c3330d6500a60d78fc8804b0c84541401f827e42c200bc0b7218d00160028533036620f400280a5002e043c68a80af017605ac0128153024a130c0eb802903aa007c78c8f291d6e389c79e821b043200ec047865b0d5e1ba420381191e7e093c7e3827904f63d0473884231f51007e0d980af114600940788ec902d6075c76b8311061e049411282270366007c46688f5038202f2078c12503d6029400b8005021e345405d816b004a054c26180290396081c203811906c63e947b28e4706d6036c10c803b197502be0b58125015e086400b80bb004a02940a981d703aa12e418981e91e523adc713824703de133c2698f4320163d12057c01f002e05ac01280a5000a04941a381d703aa3c647aa8ced03d20abc1548839109a42ac08785430c6a1b4468a86850b96211200fc23d002f005c42680250309005e09280af013e02940028137038a0cec0b58025068e007c00b854301e2046403c836d108a214442087cf027a172c31681170b5206dc7fd40af82d602940028137038a0cec3db85cb0f7e03cc3cb4025804a043c002853b048208f40eb854d119a22d41908887071e02bc47c88f507de23aa057c0af0d31043e0078005014a14ec26184b1097e12e47e1846508ee4422012c0050a6605ac00280a5026e311416781c5067604941a380250f7e2134493809f090e04f448c87f1022e06dc03790c8804b04dc00280a5038a0cec01287970f6e172c079c0a5000a071419d87b7090e04942a18c45059e0d1c3d987c30b5218b42838c18804b02940028137038a0cec29d88fb023218b4092809f0a860d1c00f801701e201e401281b7021e2114420813d0b9603ca012c029003e009400b82f8826f04941118242821f01bc2838300814b075c002854d024a0d1c0ea8221014a04dc087823d028a22fc40f88490f760c3418581b103d2027c66989350e021fb20a2c10f047a00140a283f50a761eaa0a2c355090a043c11e816d026e029411081d7000a) (ReplayFast.packedGroup 6 0x17c041836f01460bac177850d0e821b941bb8cc1050e35ba039c05f01060dbc3a0873f0dca1d141bb8c071add013e019807307b6461c1fd805f0046013c041827b05420dbc09986450b72333c205915b1add01ce30781990046403430d81a500be03fc0f382cb05b6013e01183731a4e013c8bf8cb8809f017c0418023009e03fc1038cb8809f017c289802306e6349c1ed8d35230e04a2019c04f0836008c039803300be020c02780ff040e024c267803f221e349a049c0730046017c0068c6080e7017c027851d00be013c07f80830066081c267831d050a449c34780cb0cda126c07c404f80be020c01984cf08b60dcc027821100e603bc142874d084e456c1b64073809e00cc02f851300e60a1c13f8d4a80e7017c0418033009e08441b984cf091a456c6b785b90c8a04244e18a2708be28b2027c02318c2017c0418033099e008c1b98d2719c21b9c337800d004612340b1803901ee01cc06981bb1a0500ce0198373198100ce0198041009d01ce01180d101f609bc13e8d348067017c1ba804f01de00cc07f833a8067008c65c80331842017c04184cd06fe1b7c39e86e70cde1b7434980a3041614342dc839d199e330c206880f05ae0432027c05f001a3162019c12f070200cc6608037012500ce02f8073025e0e040198513006a024c092804f1fea1292092c1f101fe01447fa8d6e8127017c0418073042a028c09b89950a12441c37385b9012501ce097838100be020c0118d271972265401b821323061b9c03985b481272e94039c659196500ce0778093024a461c02f8083004604bc1c080331a4e340c26680d1027605946914033825e0e040778093024a461c019806d00be020c03986550cb219ac37381bd01a209bc07d4073842a00cc039812708490496011805f07b634bc09b841b1abd024e02f808301de008c1fd83db01fe083409783810126441c693409380be020c07783fb07b6034c097838117f604dc660405f825e0e041d1805f083e024c6b780231a4e04941438cc0824b024c61c805f083e35bc2078d5f0046349c0928cc1006a083c38341258126017c20f8c171add03f6189846308ba296a049c3a301fa017c20f8ccf012603f402f840f09a2331c610837b0dc61d141ec919a81270494049828301fa32f2092c0fd00be107c66740fd89aa33843738691024a024c02f841f041e03f41438b6c81fb0e8c627409380be107c0118d35012632e406cc28d1a45024e02f841f004634d4268840f1a5e0e8c616837b0dc61d148cd85e51a45017e1d180fd0046116c0498427230e056c02f8c8d195a322c268856d04e20dfc371874501b2166202fd1870046017c69a81299a061db4630405fa30e017c144826f1a3d017e8c3848d00be032c06884071852347c2b4812909a23fac3af86e302a61d148a489bc80bf05dc02f86670dba03ec7f58129189d05de6148d1f02520df202fc6af00be15b40bb8c1080bf313c094805e82ef13447f5837d0dc60b8c89040fd834a008c30d845b0126109c8c382c901fa0d9c246848f1a4e32646b78d0b0512074c0688177034230e4028812901f6199c31e807b236235640408c6a834303440118d27051203f48168cdd09d2016415485030d621a540f98203198105de64c803f1981056e0ad8041006e30720adcc99006630e2049c15b1982056c64c840d1abe034c0118d2701fa0a141d18c39041e04a4049415b8046056c0bb81a1191a09fc64941a1850a0a2c69141779972320c1408cbc82b710345b683dc81f31bcc07c80d307a504366638d33190503f61cd80231a52354407e841f081a326c6ba804101a604340ad86e70cde03ec1408d3e82b70e6c36d8c9a821b0e6c094842081fb0e6c6a880231a52116c6c184d101fa109c64d91871fd60a2468686dd0dc603442b686af0e8a0df460882e30b2d03f6268839b081e35d407e810d06fe1b8c3a2919b0bca34fa086c39b006e108207ec0231a520a0c69f40938de61944093405f945e1b6a029c0450219008e0118053025e0e0424784c5074a13c42b28ffc80a704bc1c0802303ce116c1d180ff00a6109c077800d0a2d014e01181e7074603fc02f812f07020fec2078513010604bc22d848d091e092c28b801300f6058c03c80bb06de0cec13d81ee8047056c07e8053025e008c049853b047e107c041845b03320684246851302ee078c10382b50432094422e8aa50a0e2a9a128caaf0a0e2ab210ccaa10a0e2a8a0f1c45b091a078c15a8a491486117452041e3825e0e048bf8d3b02ca0a2c51a415b81fa014c041812f0702008c1348299052a144c0f1820702b5078e22d8cc1196a0ad4266837700821252049c023034a186c18382950125056e206812f07020f7424e84cf22b6078c0b28d3a823b081c8bf40fd84320e6c011840d083e116c0cc81a102ee03f46418cc719860ad41ee815b08d215ec08e8cc481fb08641d1839b0046103420f84ff0b120b3c12880fd22fe1004145842881fb43cc373866f0086116c0cc81a102ee123432284df0b7a1004214876102ca1c5c4da8a5b14b203f41fe90f684a3116c0cc81a102ee04bc1c08483091a123c6068c9919ba357c69d8d5118720a2c0b282050c8a295c52e89b514b60acc2de83d5092210ec8c0421987460e6c011840d083e04bc1c08269052a0f740e6842d193233746af8d3b1a16))) (q (ReplayFast.packedGroup 6 0x1411342219ae2088211dc991049a2e720f5c52f000a08ec0f584fc8307060c82e8be30c522f6a0c1c44703062e5c1f8899088af0bdc4c9445585160a3474a444f80263fb2226d16d22ed112677f8eb91dfa021c765444598860f5221dc43b088a0cbc1988a5c86df0b246b881c086770dbc22442c586760754162438d970a0e32225c2f305e228721b7c36f05e20bdc5d8444995ca2c3417a89d68307308c0c18bec888f2f245ce8d2d1425060e3908c650dae045c3988bcf179a060c5434445966e0ccc53e443b95522ecc1968b5c848f35c4123443981ce0032212c425172110de12d831a815b0014056442d883e0a72212d07b084910ae216842a886710cc21b8b37064e2de221bc6bd065a2cba219ca7d0d7a29c2216d0a906620c8c56d442b949245ec51c442995862c3c1998a4285630ac4151412d825a2cb2012c025141910965ba8a7906562e8a05ec32b0179018e031900e884331741d244018ba2008a1fed08d221108266e28b6d1bd9080e101820f04123ada101cdc5040637521edc3db07fa3be41078df287fb084410a8dc487b73e0477082131bc9082e1ed8ee11d6e082c77c43db87b608441018f4287ef09ac1fb82090406307a1fbc26b1856081465b43dda03e379a050c03b014100d6135803487b73cb41038f8087b300140bc817b008a0a7a18bc19b011a07020a5c19b0296160c1664181862e039c133414d863e051c0c0831a829705340a585dc87ab0d340e0802d001a039c16643d38292047a1e8c0a9225d0eb6151906d04cd09f66f48f8f04263ba2091d08d04f9014602881228083010470042e582660eb417282ed14110eb61d68644877f3cbc77182071f150eb617b82f313c504fe09f8e0e87530464323438d94762b721c4c2cb16060b321becf0b1b910dee045814907890dd613484de810f146c04383d10dea0ec21b9cb45017e2cd21b7cdad14090ba64e489cf05d2276a1b6c341138901ae035829e86d3025402f82a286cb160c14e433b84320b2218ec115227643ba118c09504610c4e31685be862318bc3128c0085d701c4231845d15410b9e081802c856b015c20342b181d6109a154c09521b9028e05190fc85430e041d241f980c607e213ec1c302e909ee10c802284a314842eb81b2849b0fc45cb42318146109a10cc5b10b5e06ca0f9c94b130a44144c341f18bf6184427e81ca83df16cc07241e383ce09ac02f82c301ca06ca0e6cdcd060d048e091800c837b3e0c1488e8c8377133460941b185123bea0d5c05b1a0906968218d728343022c0064039807219b43319022825f16ac09741998bca059c52440018072459c000418180be098a0bbc149077202320afce0f1dd2058c72d415b829604ee0a3802c826f11541e2411f81160f0a076c11f01d904be0f482e1193d04a662a83111cb9049e1298180816b0874033c0b50465018e0338063001904960ce90171f8615441f5411b87de254a089c3ff017d04360e2906c81ff003414f80f6800f001c86040fb800e0ac207bc0070c9502c600380b081cb001c28f40df800e2daa06ec00704990366003859481ab001c2ab40d3800e1dea051c0070af9025600385748107001c3f4405f800e15fa02bc00701c9015600390c280a3001c802404f800e08c201ac00720a100ce00380de8063001c06e4023800e1882006c00703550026003857d0129001e0038051009d001e01883a3001a0354363805f00a200d4020808307521b7431f803101a6302401a804101060ea436f87030dc61d1436e86e90c7e133405180330046046c07f83d1199e0e3417380070012015c02a8fe70b320eb41ab850711ca0fda02fccc500a3036401a4033806a0104019805f0752020a019c05f00a21b7431f80330062003406a848d091e333c07f81b1198a034e1d8839d198501ce17a843880a3017c01986df0e7a034c039803509a21b7431f800d01aa12342478083014641046be85b7181206c46628aed07a2102423d8389071a2bec57c8cc7147a10ac02840d3873a00c2039ccc3006700cc01ac073006902868988736810b05840f7403598d6017c0418cc100620e746a880351ab20f44011873719e60214343405f874600c2028c0551fc500d600686c701a900ce01184de8063003406a803500be00d46108c5901ee020c1cd8cc300a200cc64183650062003406a84170812333c66380d3014103de0198c8306ca00c400680d5077e1334204837f198e034e36e80d302be32c201ac0d9006a01cc0198c98806b03dc01a81cd0046003406a848d091e06c40398c6b1ab20da40408417081235bc6af84d301a603ec04183bf022503ee00680d5091e12340d88d5906d2008c1cd8d5100a229da07bc00d01aa03dc20a8c3881ef306c01180f70a2903e6256850e81ef1b9c348901a81b3008c5b6400b80161c92068c0d106ad024e84a82391b7101ce006841501a9017e20a8cc08047008c02f8ccf1a960a2c0198cac80bf003406a805f197a0a4420c8c9280bf0a34147804f8066320a008c011219500ce006841901a9008e006841701a90036027841f009e017c041836f083a103c019800d004633046638ccf0ad6190a011c00d0066013c207841d00be020c1b780a30422456c6b78d5f0b7215ac039850c801b013c02f80ef001a008c6304033804600cc65c80d91a6900ce019804f083a) (q (ReplayFast.packedGroup 6 0x385c70580871c290ad670481611ca9093e24082b5084d088e2158a170636141c0c1c50516fa0cac5dc403980720d341824157a17e11ec0ab414f9f622db4788411397122e8c1918a9081b70a5c21c9134808f0d140a8403981b60e741118307052a288418282cf048200142c4806d09b614cc29a85270432310c03c8047082e10340bd8269054e09040898ff7033a0c6421280d116da3a5c1278e451f321adc0b180388227060c2128477029e08ec08989971a562f2218dc42b142e141c53a4223873a088c06280c700ea01dc182830701b6001426d831b07f2186484884b110860f5218dc3a30742036c11180c5018e01d42118bc3000a0c1c14a826914420c1403b80bb0b120e74167831b0a460dec0068319057a105c2d08459014a034222cc42b1722285c22c8486863708dc00280c501760c5c23282cd21fe0ebc30882af001e0c6c212851888cb136c8489097096613a4241853c84470e841d180db0486001411141e596da07943458e131ca61c940408fad040e3d1a22ccf2314e9088e183829504d22884182822309b6105c2cf817b043a1194119819d03460b7c16690ff04321274233851108b1119615f81f709c50cde232850881b70c1c1d184f101b60e742b38563060a0014293852f04320cdc0f5c1eb054513c61d184f08a2b43ac21844f1873a036c12190eb060a13c4218450b855e087427e44f18486001429c852d04320cdc1518ddb04ae087427e800e89433da47d78f4d010e3eaa23cc0e501d10f4e2f28137826e0f4c4d683f317d50f4e1f783f513450ee65a490f285732bf401641d3821201f206dc07700ea001406380db030b0a7c85f414b8c7e11aa079c51716da3e4c7ca8f39010e3d7a06dc07700ea001406280c7060e142c016807b04d20c1412080bb073a0b3c1d083a301e6052c1f383f90aa20eec1e9909109620e3c00690a5095a0ae4203842501b5052e07983a100ee01d400280c5018e0c1c285802d060a0904167806d0296061415182b905761df40ef9174829703cc03b8075000a03140638307060a0904036863b008608dc84b81d305460aec0a580e50ab5074e167818581de13c2079c3a3074201dc03a8005018a031c183850b005a01ec1348305048202ec1ce82cf00da210c23c83cd01160ee400682b9057a0a8c18c80ef081e036c29d80f281b702947788efb1dae3bbc77c8eb71dea384402c81d301b6132c0c240f3942e2e4407984a1017e0ab615689bc88f30014285802d108609a4167845b08320f2423c82a31bb6094c28a8519814a145e7788ec91d6e021c7794515942e2e4405f84a08a2739f47388e99010e3a6a278c4f1203a2ebc31a8bde8a1b150c2a08a4c826304c459a8a5506622d2a211c07700fa108c113450b8062038c15140a596da0292094cb7f025104c60988ba3066629e2098c32d026114264c08b3513ca2d148dd8abe849f3dcc1278f96814b46a47af80a51c89140e2818e4d02ca381a282ca751501140e0b381611d51116628180d108e63c147348edd08b23872068ce111dae397477780d11ded140e5b6850308e63dec7d68f6720423aaa281cf951d2e3e647af8e450ed6058c01c86a28a03141c0aa41e5807e0792279c257229913c680e82ad093113a62fa85f104f5052e15c80e30576003401680e50296008a271c1d51bb6138c31d84e106d2003a271d14d055d1386229863b01c90ed61c883b5036510de0cd8436887312b41aa43f1895241ca07ac64501ea191455c82e31391034e1328fdb01a504de4d88c0107e22fba071c0e3087103ae13380eb097604da25ecabb097a2b0a057cac313ae2c2c5878a43160e189c0d780ae81eb0bdc07a44d59d263bac13c8f6e81a3058c06842d385a627ca16ac13305aa2b3a255c7e10bf212aa263c1f7001d100631c8400898725ac56283f5158512e6291845309b618e42cd85f1045209ea218c4b90861130611483f8897f12ac22944bd958e02f451a44b9a02a26641f88bc085d32cfc5a383ef1689033e5a780cf13060fbc4c342e585ca0ba425c82f51fad12e65288ae88237255408d895081eb0b844f040af81ea02ba25bcb4713020fd45a2404389521a2201fc043007d09ee1a6827a89630e3c896448b8a5608640efc38f01bd073e0e789d909162b9a0e7c1df039d12be5b68041807a010201fc03b007e381a218c431132d129e0b0803881f312d407c44a5939a0c944ee44a3899e31ea250c3ef21f1127e1fa83f31715127620b859f08ce0f321d5c9c1155a2a741d58aa489372a644b383f11549104656a8411148512565228b13161602f456b430d92e60c3450a441186562c3a186c973061a1042249c22907d51246579897107ea2bc2247c665195d12365468a8507de2a2a245c2f51621121e1f78ba914f602f45bb42df84a60b7c242c6110711120e20b83cc88ff40cc01a42478432091a23bcbe317420cc45474475897614a200ac01520a911ce5c38b7b0a0e2b4a238c471051609cc74444719eea09e475044699db2397c13a8eee866f417c19b41eb856e017c0f544659682045c4f2445982c20342223c28d16d90cde227804500f2091c19b8c42886f064c0b940858516021203ec00500f903262bd8354815702ac06443458bae10da188c62d062106d60da8fd28303160c0c0403583ce00d2066c345019909361a490d0844f) (ReplayFast.packedGroup 6 0x1b9c3328e4f180a3c941038f6a800f00fc01c823506be156c1a68005000e14dc29d852b04320344157802f01be1554218402f802a00ba068c39d089e001425a85cd212e09ec2fd8fdb08de11f41e78297096e034c0ee80d10635034e4af8a8d07ea2a2a003c39d007e00e411a835f06ba00542ad800708ea00bc005817314c20992017c427080e45b47dd800b825212da003c3a3073a00fc01c823506be0d741a880150ab601b400285390a5a0864003800b079211ec23280cf02520adc4d0830d026e163c2508fa901a2052c01e8e1e8017109c1e6840722da0ecc7dd8129019d001e1d1839d089e01b425a909700160f2423d846d0ada12d484b844f002a0d34036812904ba034c0a883cf000e00bc0a581dd8a2e144c14885530941052e06883b106f23c1c1478e5e81a30a341458e811d5a3abc0438e78801715a41a68005084e0f341188585080a0f141f18d8f088a04a401786450016034408684c2801705ec298814b00163c1428384c28017002c2828e1b0bca0ea20a5c17b16da04342818a3480c3166c2f880fb055d00fe01f8047847a00e201fc30300720d241a8835d046a446401f82990526416402a810907461064207805b00c2113c00a8269008e124408682f9226e0a5c1e783eb086a401c19e913509920d9c0ee814b23510d9e385870f0dd61b8c1bb919685f306ac21841dd85f217940ee433d97c226741fa8bdc821b2db473b91a12352384c66685e502ce1a34364833c808f09a429d8539079a011c1258435021a0d9c7778f0707a63c0a1b3c11906ee1b7438482f903ba04dc2f28ef51a023b5a0eecf0f1dbe15cc0ee42f99db6340478641dd9e1e451c76f410d96da04342bb4047800a0ecc0238492821b04dc1868e770bca4682061c335056a3fe473080c31c29036e238856b01870584211403f807208d488c835f0692113c00a830300da0e741d1803f0186168422c40c386a209a415184430186077407980db0bbe112425783790dce1b3418d833c81b70d2406c810d094d030e14b846f01b500fe1d1839d007208d488c830304d201b4167853b22ae15d42c48295082e1034000c03f01a2000402cc4af06f21b9c337800b1c0238645ea8e1a80170de4373866500b20584005835680b3395c6028e66807f00fc5b680011f263ce47cd91a90ae239147af836700b23de403f82f88003140c21c8311000226cc4ac8a3f036e3342000c3111ca6384c1d58f790002141c1fa80c3137e3f7c54d4575a2ae09a422183c90adb077407984a7889212bc1bc83b18dce199436e863f094e0c341e7856d1c2e38541d88e088adb15d415a816108d63982253c31b08720eac2ba85071c39077601f8b6d089a077434784710ad6129c079456b9ce639fc75380871d4911c67258e291c92021c71a444d96da46848d484d303c9110e1518427089a0ac204bc04104f211a41bc86e70cca110c7088557012d110e020846906f21b9c332856d04ea110c0b28eda84f315ac23882790ae115ae238828b0ad515de8d4830c812f44ac04b80811ec115d6895809701023b3a2a8c50316da12bc1bc86e70cca15442b6ce630ada3802020c03f008211a213cc2791ee6047479445719ce2397408e8e9688870a2c13a84691c1a110c762456d8ae2399a2b5c2731cda0474743455f95520ca45384443888644aa291c49b12ca0fcc54b411f8a46047a2aed0eb1f9a14222adc2fb0071155e77b8e5d02c638422a9d0f30dba18fc2a982911e8a11ac7d045539ce211ac74c455182c2059470d453194be2d841958b3088972e747a78a8a851312048b68424842b112c5d382f70a61083e10782151e2109c60ce831884df09bc14482711d0909be751826f1eed0bf66448319033a0bf2278c25709e1141670f8b6d1ca1115e22b850480d73f1485f8fc100d5139e3148c7e811f25ac4bd8975011e256218bc1a30fce0c5a1b2c36506d902f64ba895912f602f44b640cd819a0d5a01bc565047e14d45c28d870482157401b89708377068c18b403789ce00dc0608de7140e374a01bcdab1c7600dc0dd8e2489cf37ac0608e428377139c72181bb1c75153e165819b05960b560c990be84ef09dc1478e8285a70b5416980f48a9b11845fc454b8832105c15245499dca3b1c75a80871dcd151e7c484df1dd1151677084df1ef914fe7c58de704263b8a252c4a5139d115e29f82f108ad14fe4a782f312ad14c62258a0086db0a7487382a485ab0b5407a43419efa45fc770423386820db4505832313f9060e53a818280c700d403141ff83fe08ca294cdab1c86084c707451f9b92021c6e0451d9dd62db47c5451b86f62c4228cd16905b6144610c82ca8a131564284406580ca08ca284c0b9046514164a4897905ea25ba032c1a300ca16c416541e383ee078a278c219058d0bbe0ce823285cf0e4c1db82d782160b9a16ac2d513b60b5c4e542d585de0b520dec1bd1dc1138e071826485a704cc17682d2890f0f941f3861921ad120e15f861d212e008c2f883f082e70d24086817301a6067409283e6815f10a4057446786f60fd44bd894920f22562232c22907c9116622980430b3e07ba21ccaa712d20fd45554423894e1b2c19a40d981b2099c256912c82970ddc5b686dd1d6e052c77843ab8756259c0db89c086f72c341fa897886370ad418d81611cc639840438e568637)))) (q (q (ReplayFast.packedGroup 6 0x46aa800700863ff41d28009059e4584047830500d2114c14a84e11faa0afc038408f874a0d7411e8235092231740c24069a2c20b3c182803300d2090c8b4908d05be01c61c68425233101a611b80418a1210c2019c00503fa3174034822d098a0af46ed82370d32040c08581c9016200b2004c001000e0014167917306060a9c1a6830706ba0d7c11a83130a720ac4004845b079211ec20b84191f7a010401984c30dda0dec233842902d1010616784ff01f20e6c0fa84650b8604dc4d080cf067a0c442de8ce70bcd00ce1d2919903160e140198645089a0c441be8081002e05844da8a590a02297a00bce5302e2005a019c10d023200cc00b828b051e0102019c14b1da5005e1248dbd040e36d2004c00500020c0c0039173060e0d7411a83130a7214b410c835f069a0f340198001000e45cc183835d046a0c4c1e683030a7214b4002821905620d7c1a88009061a0edc038817b1f8a3f04083801707a901c61678001000e45cc183835d046a0c4c1e683030a7214b41a8835f0562001410c8009061a0ecc261902f011e01c421483f505d61bb2038c31b03b203041b88df107ea0baa004c3cd069a0014167802f09fe13ac1cd81f500d6002410b807103c204d40a880fc83c337f478982051ea104d614680fd9e06372c70d8ed109a2052a038c0fd046201c48b683b3026e0ccc194855f09360fbc5374071937a01c40f085e3087204d403782d0842f085c5b1823101fb033c1d989bd01fa01c2118c33d076608c219ec1370b1e2682118c9bd00e207842c7843883c3118c2308bf917e20cf44d3407180e207841188c03135a2fd419ec3110b0108c61fa89a8805f0f341a68005074a00bc8cc818b1bb204dc0b38393076a0edc1ef83e104620f540778107062f07844e24033a0ea0fc4154803307be0e92004c0ef084e0d8c004917721ad0c4e0f683a518ba12448cc81850832012c21884b7072601f424080d322da0c3e1998327171106161d280051bb246640c581670862034c1c9817b020e06120fcc3170599007e00f83ac815f0dc4057402f805e03420f0caaf153e441455440b381660c3a035c06b020e05ea003c0070bea17c42d08001000a0c0c1a681f500c20e920efc4b7086629fc1fa895d132105a60ec831b0b22037c7778ec90296371206fc1e122fe1a1c7cd8f391b2e37b2003c0df04d205a411a835f047a00046aa800503be11f42f9841908120a8c0fa83a503f2035400382ae83f30e9429b82b11aaa14ec2ef800507220abc02f83df01a60c4c24841df82d20d7c11e80011aaa14ec01081cb839610c206fc169046a0d7c11e80011aaa14ec16783030862001429b852b04320ac429d81cb08fa037c27582291b1e034c25b899b092246640c58339064e05844fb91051701072e29d8027039610041c883e507d602cc14b4169860a00040fc85370a7614ac183800502e645a411b81df041a2f0c0028219059e0ac416682930602109c2e883fb0bf6188c80e849906b61b5438a816921ee2f2c8a78bc8856336e421041f98a7610c40efc3070a5614dc0008005060a45ac10c81f90486077c1c782b107f20e4415741f9800a14dc295821922d614240fc81f705620aba013c60d004d06060c083048673265c5ec8a13179230d45ed431b9c2245fc7224313a332062c27a844d02c201043868e6485631734010831309e60ac2189c40f0526161a180d17505450be630684fc8043182c010403f807e256215bc3ef12c1035627b80fb01aa3512148c035055d05c608c840282df05c40b7800c821b04341478e5284cb371c28f82499bba375c2238dbe843718b43a5831282e745a40cb908d0386092400640a5841202940b98eb71df20cfc777420d869a14dc24541df832e077a0fcc1e704d6077c06f822f048507d60418ffc8397001429b81cb0bf507762c189aa80b32db402c41db8232134c2678fb4829701fc20140a596da052c05241d99df645fc7ce41d188fe403a0c0d031048505f66d28dd882e70304708416b96da3e620abcdcb0182386a0a8cb6d1e9208146fb414b8182391202ad15500a9049612c80b4821b3c1c6fc82051e9903468cc8dd9021a0342017cdd9233200bc068c5e5008101560fd81f9030200d2026d16d02f901066e78f15041a3b0a01fc97b065625b2015c119163d001e7ed83688003011c003803f0ab60d34167803906be08d4241823500da00141ce83a3083e105c20680010862136c25c84650af6121a000c17b09b616241a680050a7614b421783f104320004019804104f20f3c23483790dba1b9c31f866500563bc42358eb68057052c2358eb304ea3952003c03f00720d741a8844f002a156c1a682a7073a0e8c003805320be416402a8419081e013402d802b024a0f9c218402b82a6001429c8157079e124c2b4816b01a2130c08681511e0e3c147818efd0bca00aa0b5c1731c223b24777816b007a30ba0b9c1731f3639147af8f93007644ac32e876482e745fc87986dd0c7e05cc3b2846b1e8505ce7cf82071e75034606881511e0e3b2c7828f011e063bf475c84cb03a213941b585e50eca0c04378864f0d9a07d410d833882a304641bb86dd0dce18fc33281511c2a00f40a541518eca11ac760414b9e1238546028ecc81a30a34017917f1f6a3d347d587651fa2203a017c28d1f7207640ed91a106ee) (q (ReplayFast.packedGroup 6 0xd2400084dd03de14f2024c067046a0014152829d01c2047c23a81ed0862124402e84dd0092043c059405d82620a94022829d01c200142278079073a06ac02e810d052e0aac8b6836c826310846c3411f80ce152c0b440d9a092099a05cc9c7156e0bd455940678016019c15280d908ea047c136843104860d3c05c81db09ba0724271916d049d047e0058067054a12da06cc00b00ce0a941728243096e10c40de850903be02048b6811f2091019e005806701b207b483f849102620f6a06cc2430a6e0364002852b0432019c005907f096e09b424881cb04ba4124157819b03ee0b2a0e5ca9501f2077c1ed40d98396036412141cb80ce002c23a8c4104da12da06cc0670016004420c8027096e09b462081cb096a06740ff40678486002c14e806704a607840f680d9071a07f421283da81b30cec0e783f508ad019e1a7800b053a038416d80670c7610640f680d922da07cc0fec39d0a2907ce248827d07fe0ce2033c00b083a14dc0f98419004e0a74070810b00ce417c7e683a483e736e427580f906da0bbc82441e59dc22db47be41e1853a095c0708005021614dc157821d03ee019a0edd12d226a1a620eccf911efd072e62090d3209211d20dac28504fe0a1c751418b84de40aa0c2c2ab04f5041e3228989020e141c4b541818016000420a816882e7038c12f4169804218e41a481ca82832c645ee400b80020e04005413587220f92046c1410119002e09a863b00021374896853d08ea052c0b4814d001605c6072826082d304d431d800109ba14f40a582a301ca0c120a6c52106963f540a680e5869a0aec0724135826a090a0a8c15121c626420a8c32120062e044fb865f131d04d618380050296000426e839f072e04d4182414b883a0002040c3e918ba0202059c0b304521a6209ac52b0432376c279850a825f26ac54a412d800a11d489a84650861043605983ea80c317d40304007865a001a083c645131226144be854301fb16a410d40f383e61912061c0f307ea030a078c30d092a0e44233800f01e202ba07dd11515ee05ea079c4c3162629143008b108187130c4ac89790c0225ea037c4c300de2d4c06189e680df0fd45aa89e900de110206fc9bf07ea270206dca5d12b60fd452f40d58a9a300a061c06f0b5902c65218a3f220a26ca052cb15161a118c5234009861e0022047c55904f5020e2f885f50b3a0a42040c3e707ca02dc8ce406988fa05ea01fd16d19120f0a019d03b21b900be0b385e50a0900ae77c8b6d1f35009618d80251df23adc7778dc51466314401540259452076c06f401d803a192409e8024803b04f4096864880132a441948a6c800f0ccc5754001800e00040028009003a14e48ab802f082e0a542cf849d079a00cc1a4823d06be08d41588069007e0e6c0fa8081061901a6000801d0a7200cc11a82b100120bec1af823d069200bc20b83cd000a12742cf840d05320a542c4915704d2001c167806909fe0e6c0fa85c3010204dc4d083110b7a03f43ad87530bce02c4291805980b2140a040c0050766124c138903280d30f3400283a51bb246641da8da5026e2684291849b0a0e02c2019c01d000200bc0028009093a0a542968539000e18ec6aa8305043201a41d28fe5006607d2034c3051aaa13ec07d8033811e0b32017c009003a455c29c82690002001c002802f079211b420c840905460914019834906a208f41af823505f60ac4034803f01f20e6c232830c807f09a400283a5014a0c341c8800f068a125401f83f5082101a67de8005059e005c7fe80f9073607d42329033061203cc09b89a101b60c445b6837904ca1b74373863f0d9a030c19a85a9056a0d4c3b087590e621ae40da90cd01a201bc4c640179f7a46640c5844d06fa020400b872502c21984332866b0dce3fa41bc8f00806700240178419003a11b4003863b054614b40008007000a35541828cff04ae003c2ee808301aa0e92017c009003a000400383cd005e0d2411e835f05f6110c0818293021600cc0838ffd03ea01a481983b30619041e1e68005074a0c341db8393005900ce0048001005e0bec221810b0526040c077801d0a7208d4158835f047a0d441a483cd22ae09a400382cf006613fc7fe81f500d240cc1d9813713420c4407e810703c205442c68f031b96386c0a58ed0820f1794058850502ce148a07ecb63041202c4068806f131a25fc09789a481a3046c50d83f3145502c62318641093616a4286821a80d30c640cd82fc806746640c580d11bb2059c18b402f805e001c31d801d079a00248ab853904d200040028305006601a41d280a508560d148b690a5076a092a017c0070c7600741e6800922ae14b429c8001000a0b3c1828219006601a46ec83a52332062c1c28167005e45a41d78389076a060c1198b9104462ebc0aa8640805f37648cc818b02ce2f0c31d8243039210e4284802f026e126c2f28f2280d30c146aa8ffd03ea01a414990ff011f45a40c0406986c60c02019c3051b7200cc1d2401d8002001c0218ffd074a11d400482691aaa01a420b841905464064047835d047a0d7c17d801f0b66120407283550a7a007407184c9072a0f84248919903160794069837d02c2020400b408f8002001c0218ffd074a0024034841708320a8c80c8269059e023c8cc80a4811f001404781730511023e020824280d3) (ReplayFast.packedGroup 6 0x9e476a82751cb500a60198535000e107c021853b046a41d41c080290985010e01985350a76001c17291650702010c6bb80791dc23df47b68b6c8087107c003403584160d02019c04309b600140198349047e12fc1b0819500c2166c0028493086100ce021805f083e0b9401a8533082e4594019817b003a3db201ac2e50086017c20f84db000a12ac25f82430a5617c42fa834f03ea028c157821d006a13a420d883b0092025a051c5f50be2090c1a781f502f615ec81d8f6d08e6135202fc043083e12dc2b385330ac6159420b8033055205ec12684bc8037019400d826d0696017a022c3910925010e02185270a5e159411f8239008a019c19b4045800a107405a907f20be113c0228247014609b419b40b5874a317401b40b1816245fc0ab40b19bee0304726408983ce09ac27082c308b1020e2cd85f10bea0a4203cc033003901be774917f1f110196874806680b70fb40a0405383aa020a026c241096100be844836508a1007e0268aa7155e1174551401b80ce3104136400984ae0864165821d030d001e00d8235003e0e5c62e8001000e0a941ce839b1b0e0e5c0048005005e0f34173830c805f152c003401f803608d40048381001214e4296853b0036014c003826900020a94017805b00da0e8c82f851d0a96007c5c7820b027e059c21c85070755007e08f85450a8e066400f405b84d20a9400283a5056213ac2a58065061a04dc1ee8b6d1dda3ba42f28ee0805f0a741528269000a01bc22783a3008a01e402d905f048e152c1e68089041602bc058802f016a0ecc09b40b5809a02ce17b89bc81632e7c0a740af88720bdc17080df12990226002830d00d2124c12d80bd07ea1252037c2a5000a0e9415884eb00ba019418689a105ee0b8408d80d107ea27c2032c84307d602dc16b405d800a049c28881a307d60c3404f89a1026e080c17b832b0236127c4fc401b801214ec31d800b0a7214b400d839b073a001c14e8005048601942ae805c80cb095c0668f3500c9006e003800b054a0a7407080090a7618ec29c852d00a6072400283810a96042c05782db079a01bc28780f909d613b48ae836d021a3ffc1258a730036022406e406f84d200141d2851d20be090c875806f061a088c10540af8a7618ec29c8257000a090c06680b4813f126c29183f5013d0296012816702ca381204fc49b056e148a037c25b024901ae1c0800080bb3f346c3830c80a7001c8ab80088027004c21f404d81aa118c22f8bfc804b3a347bf81631c71001e0048381013e00040048539000e08d401284c301ea04cc067804d20fe0ac41ee80e7020d01360008005038a194c306804d002a0e74022810c809b000429c853b056204c4287839b026a1f8c0354025800e08d404f8001001214e4296853b000a09b4012841920fe0ac4029851118820b4c02684b501f2017406180ae80a70f5c009840f0832000429d80050336064c0d1900d0c12183418f816d152a0fac25a80f900ba03c2012c00104da001c11a809f001214e40e286530146182c012905f05610096165819b217d001e04f80ef0002002429c852d0a7600141728243000e1914012907f178603cc06791bd00dd009631d8243000a036c059855d019d001e29d863b05ca03bc00085390a5a09b407080db0832014c1eb81d90026001c2ae804d0495001e136863b0432033400382cb09d6061a003c26d054e03346c38025014a001c05840db814608642a780cd845e078a051c0e1014502ce162819b05a9028e62081dd04bd027e0008067001214e429d80a3046a130c07a8133019e00a42878db909d60e8c09a80fb07ba1f8c05980da8053000432280f502660634098851d0a0e262458b81b7013e00a488c8b27041604fc0f4831d02c203347974029931206dc29d8b6116b201b406786450242036c014872f0ce6424c5aa4121886e0aac07d40f593d2252c1fa89e6814714e429d80050c76090c1a780cf07d243ac2ac87e301460ed2073cb6d20e102ce5b6815e80d32c3456682e313ad0126131826101ce412200fce3b09be383a004c04902960024021800b038a0bec00f806908e9024625a85af02410126024804302120022024c2a5008700240218001029610540bd4043896e00240248475016609b454a814301ea010c00289ab22da176412880e909921374094800902a610c4248841921d60fa40ec839d052e0ce481e85290a7e01ec1fa80908253012423a80b304da2a5400489ab0c12194c121411f9dda45fc7c640f581660124004811f01ea08d417240f588ea010c16e86530c16182407a812f0241047e004804908ea02cc1368a951356182432982e4816712dc033c067036a02cc0d88e5c81670a0c1408e6a80cf06f422a8eed051e396a024c0090092052c0344049896e01240338009188a0b94872826d152a03e44cd8431092243ac1ce83db02a20ce2033c069001101260048c450485002603382350092266c25b80b308ea07b4004800102960d7c26e81290a7a44b40a681708013010c248843100121374087812d01020e646c3400989220bb40989097027e082c004916d09022e3c1ff8167151502ce02484b70922019c11a83490c7214ac29b818106c205a41368191032617cc82481f50166105409840b3800a00540c2825e80bb004483f900f1b0d0126024818108ea019c17d804306be))) (q (ReplayFast.packedGroup 6 0x1dc03a80c5018e0b3c17f82db0482073c1728005001e015c51184890c6a0d0c36086d1001a00b40e082210d0616942d88a27212e172c3428541143a0e74875400d8482073c03b8075018a031c00780570d821b5c36786d1064601e417982f1000a288c31a800d0086289a006c6c309120d0c16d85cb2002091400681bb074e0b6419d400d85b60bfc167800d0592022c2d280810d0a150410a407980f2275411b807913b616a42448241039e18b44e7807700ea0314063800f00ae079c00282e505b60b3c03880b9212e12a427c80450442274c044856f00b21a944d986d10d8101e603b8075018a031c00780570686079c00282e50482073c16d82cf00f22ba4316823700e202e484b84a9008a2b7c054856f0d4e1c5457085a9022e43dc1e883fb0b8e172c5758ae300b2052432b8a390676116c04c407985ea06e458281170482073c31a807700ea0314063800f00ae079c00282e505b60b3c11b80710172425c254804515fe15bc35586a515261b4409c8359148e0c9402c8b1480af015c03c8ad915a20bd44e64079800a0b9416d82ff02b6003485281c080af001417282db05fe02441298079005a00c402b814701d901e617290a505b5003e00282e505b60b3c03a807701ae00b4852800f00f2024604882f105ee2df2048c9fb05e627d203cc00f00f209040e78343012218b428382f705e62e4c0c68a030b8e16a404b8685013f1d1c2b0409785e60bdc2a08543042a14244ef409185b60b9403b82cf01ae01d4002802d214a01e4063809103a6060a048c00f07460b3c105404382ee2e12007c2db05ca01dc16780d700ea001401690a500f2003c58a8ad9046e2ba412081cf0c4e276c0dc832506b21b4436182cf05b62c1424480c50172150c88b85a5058e09140219001148e2c24046820107762e5419d400f80ee0b3c16d82e501ae01d4002802d00f209040e780c70c5a02445708aeb091216a411b90a501722b442a185c7222e1d1c3b480970ac210ac2dc83d908b6003a04bc5c70c5a445c3a387690ac216e42f440918482073c3168077059e0b6c17280d700ea0014016807905ea275424485a9011327741728241039e0b6c11b90a5017212944e68543222e1b44840833a80f3001417282db059e01e425d84ad09e101e6172838f05b60e8c15785b1073a13f2038c2570121012e0259124807f00fc038832300f101c64fb8079007e0c8c038407d96da0f72038cb8716ea0bd401f81af00e2044c2998b7b00fa2c6c2a184730e9d01f611b8006807f01c4089853314f22dec5458b87007e26ea03cc007170a01c4089853308e627fc53c8b75064e2cd41c78b8716f618b422583ef172e0fe41c28155173101c6038907d14f101c6198870480df09046dc406b81fe03dc0cd809c80d301a41998331157901a651a832f147100be017806e80c3062c13b8f711d29017e039864480bb070c03b807500f9016e098912480b3001c23e822680ab0904003404b84821264178901c80933e245b68ee880871b1450c40418006317c65b919519d500ce0e1817902020414019403f80e62a1a01cc415074900d626e8000806702b40b7402f806609f2015d06706e500a6644801c802f06b40ba8bc2802b182c17c400f8c4a179a004c319191204ea003c009000e002e29a806a800f0024005823f0002106c003400b8012001418283070016136c2d084170836000411c85270aca086400b400b80120c1c01c8305069a001400585670a5e08e429985270ac6159410c8015002e10740074017860e458401c82cf074a31740388253007e07e200ac00504f609a41a68419082a10246ed8cff06d20e940d985dd07220d8c00b898a801f0e5c0f54009805209a4002802f0a6a455c003841f0536003c11a800905b60e0420b840d0aba00aa007c02f0a6a090c014853b0a5a14e400380050b3e003c20f829b22ae0e041348417081a00547f284eb09de0e8c025803500820964086830d0092027a020c3a304ce032c0208043009301641018024808702bc1ee8b6d06ae396a020c0bd092a02c41fa8a4300d2029201ac3a309d60a6c134800504aa043402e802b813e01640124015879a0a6c2c48005006a113c1ce802b002a44640648267078a08a402284fd033a184418f402b84d200d41ce83cd000a086408880410056027c1d980428057016401580250422155a021c4390086141c4b38aad154a2e340df82eb09cd010e0a780b30a3901061868495017a0f3400282290766011427e8c75016e0744311851b07ea290c5838ab5161e2b5458084610a8617f201ac3a502620e44186402f805e08fc003841b005200bc11f80070b42010c26d913508a609a420b840d083e35b4069805b0aa205ac2ab402f805e106c01480410472159401780b5089e010c5e181c9002a01b42c485330ace09a420b841f0536012416d80c900aa00d414b855108ee26ec543905d19a101261348111170a10940f240438a964582017c0410aca158c2938533047214bc01482a5083a0a94081810b021203bc00280b500da113c82f839d0832103c123810d05b60f0401a802f071a11dc5c7823b20ba0ab2020c029000e1684121841f0c760a6c04480408067083c6fd82111b95002629c852d0012095c2634029806614ec29a800720ea010c11a90dd22ca02441f881fb07020b4c01a841f0052) (q (ReplayFast.packedGroup 6 0xc11b823d073613fc120904d0026006c0d6801d22da00c44de801f0c5a2c8c1c381e516ca2dcc1988a66803b03e41b6401b853a00f401d91b122da0d94075401180220024846809c8027152403e80368023001400a839f073600248b484d70482107c00980110832103c049823d01f213ac0ae82e503da18ec26085110496006c880801c8003106c000403fa2d21442001c003182900de2a484df1eb23e1479780871f0d008e2f88022805f001c120814a803b00740f2402780aa001c20a841d08360e5c1d0839f0246009c1fc848d006e449411e81cd005d009e20a841d07420e5c0138b39007e00de11e8123091a00dc012403f882a10741d08123072e009c59c848d0c26183430c908d22d20e0c1cf9125007e071c020802e807f01341834027882a0e0c20d8525004e14f2016ce05008a36dc016803e808b00b47478045073e3a4a022ce5b0426133c0d48e7a805b00b46db8e7b1c0a396c03f8750804717d401140299b0e00a2020c04f008900ce26c80410365000e0018032808b000c0314043800611e2020c003012900f600187728047000c01140378482012a015c351007a00dc178802a806f00f41209011006e029c1a8813d22da10ec05f816514c500de09e835100120904808803d037208dc52591890da21a94846800f0a86062408a822b006e079c242831e807b27b419889b4806f00dc01e8b2506622caa01ec333065a2da201bca65149e0cbc5344003800601b401e4003800600dc1cc803d832e001a01bc037005a30ea01bc037005a309201bc1a70c3e0fac1358087006e000c1e3819f077900de0168c3e8007000c01b82ff0072051465b914b1a6100de89c826b03ce0d3c1a4803d04860e8c01b403d8746065a006c5f90019005629d80148077002405540358a5e00d2017c17d233100ae0348aeb158e0cb45244025814a009472081611d210056003823d0056005400cc31500310056299802b0002001c11e8005060e0c142d0820d002900ae01d802b000e08f45c28005001202ec299803d1b0e0f6c294853f010604641bb800d0dce123c017403d95ba2bcc4e88af515e201cc577402b800e08f45c280590012107420a840b0836423432b82a500ce00aa01dc39f000e08f400480bb0a6600642f885f50b4207d416e83f7008100e602a800080630bac5fb402d8012001a014c0291b863bac771833f1d6900a610f917f1bce10f479740158a6e009c0028305072e10741838ddb09e607c400a82ae8033090400c839f000100660068027000a14ac29d84d7001209047f280f90736003c288908d07f24124032836d05d1003e0049168801b003c26b806f0019003e00680050bee17cc004852b0a6e00e42628c5d011e3f32006c5f7001a17cc00482411aaa07d401c400d801a45bc20c839b0bee003404d80090482361c0338ac113922b0c562805f1579003612083970001002602383a1001a0e8c05d80091c863bac7c590f30dce19947ae803b1ae50026004800d001e0e7471e400f801a02ec0078ee3007a13341bf86e70cca35cc763400f801e02ec103918b001a3d6408e800f8012003c00683a301763894798839900310026014800f001a0e8c05d80091c4a3cdc75a8f27099e00ec7968f1700320c2c03f869f010a3ccc2098e6e80333ad478b807f1e6e133c02140098052003c006807500ee0e8c036802d027e383c71b8241047a001471c8e3300120c2c1398ad7139a2b4455d82b30372006414d86d501de437a016c029001a0e8c05d802d1ede3b54103918b1ea500b600680c7018a01d403b83a3017600140228ec719d63d747ab8273040e0284251807b02c200b40188e7a808b003c00683a3017601147c08ee10416462a022c07f001e00341d180bb061601141d083bf007a2d6c24b81a4808b0014014818d00ea01dc11b823d00122ac41a3800d00da090456b8ab1139a2b4411282b30372006436a86d70ce6063c095815901de017451b4029873a00a2021cb5b077e014a014c00f001a01d403b83a10746075c06380c5017600a4071802d008601141df80c5018e0e8c05d802901c6075c016804300f600f40288eeb099a2d42028c03d077101160eb80e3005a0e8c05d8053008a0a9c028815b011605cc1ba854880a73e2c771918b1eb101160228eeb1dca3ad4266880f18a22c7a022c21f21e605fc36e8f17169a3d6a021c13f1c1e38f47198e251c76021c8798e3f0dba022c349880f054e014201fc3a11d1d00a60a28040801f01d40639091018a08dc62e83eb212e13e425a84b30952446411e911b03aa003403b803f001e00241b783a100d601740218f6d00c213a4014404384820794174853b0039003e0ea80e3001e0ae4271403f8742031c11b911900ee425c27c80750442429413480c5047a446c00683a30482010c007808d008a0a9420c83cd007e0792022c2690a3a014c11181e4808710b414d400f83aa038c16081a10059003611e80c7018a01d403b82e5000a003c0f3805700f2003402282f70086085411b8b1d0ade1aac5d6811700e202245404071835e368a022c0790482073c0068a090a0e18b4062800f03ce001417282db059e08dc03889df212e150c2548045042a15bc352809e801b01e403b8075018e001417282f305e200344e18089853e2fa2021c0c500ea003c848838b07d5003603c82f305e2) (ReplayFast.packedGroup 4 0x380030002002c2968539047a001400780110a2200241c0800c8023002c004800307160a82005c027000600240008241001608dc02d400d81760b6c014400b800200540048003001608f43348d870719002e001800904820204087838b074900060008241006a0034017800b0a7a08f48b98305054618ec072400d807214ec013400184820002001c003001a08f400c400d8006090400581ec8007090400184ed1ff9000e0068417002a0034001823d000a005c1e5839b0022019c00940178482005411e863b0085003600a8241001a14b40f6400d802a000c1209075002a090407480030022019c00483fd002a000c1c0823d05ca00940f2802b14a5000e26b80090482000c006838f0a56001400b8023054a0a7407080f91fca45a4846851101b1005e002860b09da00cc01040038a96000a009c24109ae1f8c004815d1fca14640094003801242348b48003000a08dc11e8269073e0e6c26b84ff0482006c2c480f902ba3f942608511083e0b6c02481e5005a005c14d8025048a0074064916d019610ac1ab83dc803b090401889bd003e18b4286838718e203f45b2401b800a08f4152829d01de038400e82db0035007626b8009048205747f2803e803709a41cf8049053a0914004908d22d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24716 : (runProg 6 (evenMask 217) (s24716,get4 s24716 0) p24716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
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
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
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
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h38 h40 h84 h86 h88 h94 h100 h106 h108 h118
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u82 := (R u118 (R u88 (R u86 Z1115 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24716 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4134,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,(R Z5004 u76 76),Z969,Z969⟩,⟨(R Z2107 u42 42),(R Z5870 u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3237 63),(R (R Z6884 u70 70) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4374,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1300,(R Z5146 u124 124),Z1300,Z1300⟩,⟨(R Z2398 u112 112),(R Z6100 u70 70),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3463,(R Z7081 u85 85),Z3463,Z3463⟩⟩,⟨⟨Z491,(R Z4620 u38 38),Z491,Z491⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R (R Z5299 u84 84) u107 107) u112 112),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2654,Z6402,Z2654,Z2654⟩,⟨Z3689,(R Z7251 u82 82),Z3689,Z3689⟩⟩,⟨⟨(R u15 Z730 15),(R Z4817 u38 38),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 (R u100 Z1749 100) 106),(R (R Z5674 u38 38) u107 107),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R u113 Z2955 113),Z6599,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3914,(R Z7640 u94 94),Z3914,Z3914⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4176 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z5043 u76 76) u107 107) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2180 106),(R Z5964 u82 82),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3263 127),(R (R Z6917 u70 70) u85 85),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4426,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1338 u82 82),Z5184,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u49 Z2517 49),Z6147,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3522,(R Z7125 u94 94),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z555 79),(R Z4692 u107 107),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1501,(R (R Z5477 u38 38) u112 112),Z1501,Z1501⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6450 u94 94),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3739,(R Z7303 u85 85),Z3739,Z3739⟩⟩,⟨⟨(R u79 Z750 79),(R Z4881 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5723 u38 38) u124 124),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u106 Z3010 106),Z6707,(R u106 Z3010 106),(R u106 Z3010 106)⟩,⟨Z3996,(R Z7704 u94 94),Z3996,Z3996⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4230 u84 84) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5068 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2312,Z6000,Z2312,Z2312⟩,⟨Z3320,(R Z6978 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u40 Z366 40),(R Z4500 u112 112),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1381,(R (R Z5229 u84 84) u107 107),Z1381,Z1381⟩,⟨(R u113 Z2537 113),(R Z6196 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3585,(R Z7185 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z646 79),Z4726,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5553 u38 38) u107 107),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2814 63),(R Z6512 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3799,(R Z7349 u94 94),Z3799,Z3799⟩⟩,⟨⟨(R u15 Z768 15),(R Z4918 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1920,(R Z5793 u38 38),Z1920,Z1920⟩,⟨(R Z3097 u44 44),(R (R Z6749 u82 82) u85 85),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4324,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1283,(R Z5113 u124 124),Z1283,Z1283⟩,⟨Z2358,(R Z6056 u70 70),Z2358,Z2358⟩,⟨Z3376,(R Z7044 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z440 65),Z4544,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1403,(R (R Z5262 u84 84) u107 107),Z1403,Z1403⟩,⟨(R u49 Z2595 49),Z6264,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3635,(R (R Z7227 u82 82) u94 94),Z3635,Z3635⟩⟩,⟨⟨Z688,Z4760,Z688,Z688⟩,⟨(R Z1655 u94 94),Z5585,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2881 u24 24) u54 54),Z6554,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,⟨Z3863,(R (R Z7436 u85 85) u94 94),Z3863,Z3863⟩⟩,⟨⟨(R Z887 u22 22),(R Z4966 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2016,(R Z5815 u38 38),Z2016,Z2016⟩,⟨Z3190,(R Z6790 u85 85),Z3190,Z3190⟩,(R (R Z4086 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4142,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z978,(R (R Z5010 u76 76) u124 124),Z978,Z978⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5886 u82 82),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3248 127),(R (R Z6901 u70 70) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4388 u38 38),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,(R Z5160 u38 38),Z1304,Z1304⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6118,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3489,Z7104,Z3489,Z3489⟩⟩,⟨⟨(R u106 Z504 106),Z4638,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1447,(R (R Z5305 u84 84) u124 124),Z1447,Z1447⟩,⟨(R Z2668 u36 36),Z6410,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3697,(R Z7261 u82 82),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z735 15),Z4823,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1786 u36 36),(R Z5679 u38 38),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2965,Z6615,Z2965,Z2965⟩,⟨(R Z3939 u38 38),Z7648,(R Z3939 u38 38),(R Z3939 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4184 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1145,(R Z5050 u76 76),Z1145,Z1145⟩,⟨Z2203,Z5980,Z2203,Z2203⟩,⟨(R u63 Z3267 63),(R Z6922 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4452,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,(R Z5189 u112 112),Z1343,Z1343⟩,⟨(R u113 Z2525 113),Z6166,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3540,Z7133,Z3540,Z3540⟩⟩,⟨⟨Z579,Z4700,Z579,Z579⟩,⟨Z1507,(R Z5519 u124 124),Z1507,Z1507⟩,⟨(R u118 Z2787 118),Z6460,(R u118 Z2787 118),(R u118 Z2787 118)⟩,⟨Z3756,(R Z7321 u94 94),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z755 79),Z4897,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1885,Z5731,Z1885,Z1885⟩,⟨(R u63 Z3024 63),(R Z6715 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z4008,(R Z7731 u94 94),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4238 u84 84) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1247,(R Z5072 u84 84),Z1247,Z1247⟩,⟨Z2319,Z6018,Z2319,Z2319⟩,⟨Z3325,(R Z6992 u70 70),Z3325,Z3325⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4510,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1390,(R Z5235 u84 84),Z1390,Z1390⟩,⟨Z2541,(R Z6220 u82 82),Z2541,Z2541⟩,⟨Z3602,(R (R (R Z7191 u82 82) u85 85) u94 94),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4734 u76 76) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5557 u38 38) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2826 63),(R Z6531 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3827,Z7358,Z3827,Z3827⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4923 u76 76) u84 84),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u118 Z1958 118),(R (R (R Z5803 u38 38) u107 107) u112 112),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u63 Z3138 63),(R Z6756 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4336 u38 38),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1288,Z5126,Z1288,Z1288⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6063 u70 70),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3413,(R Z7050 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z450 65),Z4552,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1407,(R (R Z5266 u84 84) u124 124),Z1407,Z1407⟩,⟨(R u49 Z2610 49),Z6292,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3642,(R Z7234 u82 82),Z3642,Z3642⟩⟩,⟨⟨Z693,(R Z4766 u124 124),Z693,Z693⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5607,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2912,Z6560,Z2912,Z2912⟩,⟨Z3873,(R Z7452 u85 85),Z3873,Z3873⟩⟩,⟨⟨Z922,(R Z4976 u76 76),Z922,Z922⟩,⟨(R Z2027 u104 104),(R (R Z5833 u112 112) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3199 u54 54),Z6825,(R Z3199 u54 54),(R Z3199 u54 54)⟩,(R (R Z4100 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4154 u38 38),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,(R (R Z5024 u38 38) u76 76),Z985,Z985⟩,⟨(R u106 Z2170 106),Z5918,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3253 127),(R (R (R Z6906 u70 70) u82 82) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4406 u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1308,(R Z5164 u38 38),Z1308,Z1308⟩,⟨(R u40 Z2469 40),(R Z6126 u94 94),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3496,Z7114,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z513 15),(R Z4674 u107 107),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1465,(R (R Z5310 u84 84) u124 124),Z1465,Z1465⟩,⟨Z2700,Z6426,Z2700,Z2700⟩,⟨Z3706,(R Z7287 u82 82),Z3706,Z3706⟩⟩,⟨⟨(R u79 Z742 79),(R Z4850 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1797 100),(R Z5704 u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2980,Z6628,Z2980,Z2980⟩,⟨(R Z3976 u76 76),Z7684,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4196 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1174,(R (R Z5054 u76 76) u124 124),Z1174,Z1174⟩,⟨(R Z2212 u44 44),(R Z5987 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3271 63),(R Z6931 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4470,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1357,(R Z5210 u84 84),Z1357,Z1357⟩,⟨(R u113 Z2529 113),(R (R Z6176 u82 82) u85 85),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3555,(R (R Z7173 u82 82) u85 85),Z3555,Z3555⟩⟩,⟨⟨(R Z589 u44 44),(R Z4710 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1516,Z5529,Z1516,Z1516⟩,⟨(R u118 Z2793 118),Z6482,(R u118 Z2793 118),(R u118 Z2793 118)⟩,⟨Z3762,Z7334,Z3762,Z3762⟩⟩,⟨⟨(R u15 Z760 15),Z4902,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1896 u38 38),(R (R Z5748 u112 112) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3062 127),(R Z6727 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z4020,Z7763,Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4246 u84 84) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1260,Z5103,Z1260,Z1260⟩,⟨Z2342,(R Z6030 u70 70),Z2342,Z2342⟩,⟨Z3352,(R Z7000 u70 70),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z414 1),Z4522,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1395,(R Z5247 u84 84),Z1395,Z1395⟩,⟨(R u49 Z2549 49),(R Z6236 u85 85),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3614,(R (R Z7198 u82 82) u85 85),Z3614,Z3614⟩⟩,⟨⟨Z669,(R Z4743 u76 76),Z669,Z669⟩,⟨Z1606,(R Z5564 u124 124),Z1606,Z1606⟩,⟨(R u127 Z2846 127),Z6536,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3843,Z7394,Z3843,Z3843⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1978 40),(R (R Z5807 u38 38) u112 112),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3153 127),(R Z6764 u85 85),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4056 u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4352,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1292,(R Z5134 u112 112),Z1292,Z1292⟩,⟨(R u106 Z2381 106),(R Z6078 u70 70),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3432,(R Z7057 u94 94),Z3432,Z3432⟩⟩,⟨⟨Z460,(R (R Z4600 u38 38) u107 107),Z460,Z460⟩,⟨Z1411,(R (R (R Z5281 u38 38) u84 84) u112 112),Z1411,Z1411⟩,⟨(R u113 Z2624 113),(R Z6310 u85 85),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3651,(R (R Z7239 u82 82) u94 94),Z3651,Z3651⟩⟩,⟨⟨Z710,(R (R Z4775 u38 38) u84 84),Z710,Z710⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5621 u38 38) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2930 49),Z6572,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3879,Z7577,Z3879,Z3879⟩⟩,⟨⟨Z940,(R Z4988 u76 76),Z940,Z940⟩,⟨(R u40 Z2039 40),(R (R Z5853 u107 107) u112 112),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u118 Z3208 118),(R Z6835 u94 94),(R u118 Z3208 118),(R u118 Z3208 118)⟩,(R Z4110 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4168 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1037,(R (R Z5028 u38 38) u76 76),Z1037,Z1037⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5942,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3257 127),(R (R Z6911 u70 70) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4414 u124 124),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1330,Z5169,Z1330,Z1330⟩,⟨(R u49 Z2511 49),Z6132,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3506,(R Z7119 u94 94),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z524 15),(R Z4682 u107 107),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5430,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2718 49),Z6438,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3733,(R (R Z7296 u85 85) u94 94),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z746 79),(R Z4873 u38 38),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1848 100),(R (R Z5719 u38 38) u107 107),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2990 u42 42),Z6670,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨(R Z3984 u84 84),(R Z7693 u94 94),(R Z3984 u84 84),(R Z3984 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4210 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5062 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2301,Z5992,Z2301,Z2301⟩,⟨(R u127 Z3294 127),(R (R Z6971 u70 70) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4492 u107 107),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,(R Z5222 u84 84),Z1370,Z1370⟩,⟨(R u113 Z2533 113),(R Z6188 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3572,(R Z7178 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z621 15),(R Z4718 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1524 u22 22),Z5539,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u118 (R u86 Z2798 86) 118),(R Z6495 u94 94),(R u118 (R u86 Z2798 86) 118),(R u118 (R u86 Z2798 86) 118)⟩,⟨Z3773,(R Z7343 u94 94),Z3773,Z3773⟩⟩,⟨⟨(R u15 Z764 15),(R Z4910 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1906,(R Z5752 u124 124),Z1906,Z1906⟩,⟨Z3086,(R Z6737 u94 94),Z3086,Z3086⟩,⟨Z4032,Z7850,Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4316,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1267,(R Z5109 u107 107),Z1267,Z1267⟩,⟨Z2347,(R (R Z6036 u70 70) u82 82),Z2347,Z2347⟩,⟨Z3359,(R Z7040 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z424 1),Z4536,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1399,(R (R Z5256 u84 84) u124 124),Z1399,Z1399⟩,⟨(R u113 Z2569 113),Z6248,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3619,(R Z7217 u82 82),Z3619,Z3619⟩⟩,⟨⟨Z679,(R Z4751 u84 84),Z679,Z679⟩,⟨(R Z1630 u24 24),(R Z5581 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2852 127),Z6540,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3858,(R Z7424 u85 85),Z3858,Z3858⟩⟩,⟨⟨Z878,(R (R Z4934 u76 76) u84 84),Z878,Z878⟩,⟨Z1990,(R (R Z5811 u38 38) u112 112),Z1990,Z1990⟩,⟨(R u127 Z3165 127),Z6775,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4362 u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1296,(R Z5139 u38 38),Z1296,Z1296⟩,⟨(R u106 Z2391 106),(R Z6088 u70 70),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3452,Z7067,Z3452,Z3452⟩⟩,⟨⟨(R Z482 u42 42),(R Z4610 u38 38),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1416,(R Z5287 u84 84),Z1416,Z1416⟩,⟨(R u113 Z2635 113),(R Z6336 u85 85),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3666,(R (R Z7245 u82 82) u94 94),Z3666,Z3666⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z4782 u84 84) u124 124),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5659 u112 112),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2946 113),Z6587,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3883,Z7591,Z3883,Z3883⟩⟩,⟨⟨(R Z964 u84 84),(R Z4999 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R Z5864 u112 112) u124 124),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u118 Z3220 118),Z6847,(R u118 Z3220 118),(R u118 Z3220 118)⟩,(R Z4122 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4136,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z972,(R (R Z5006 u76 76) u107 107),Z972,Z972⟩,⟨(R Z2108 u42 42),(R (R Z5871 u112 112) u124 124),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3241 63),(R Z6885 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z206 1),Z4376,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1301,Z5147,Z1301,Z1301⟩,⟨Z2401,(R Z6104 u82 82),Z2401,Z2401⟩,⟨Z3465,Z7095,Z3465,Z3465⟩⟩,⟨⟨(R u106 Z495 106),Z4632,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5300 u84 84) u107 107),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2656,Z6404,Z2656,Z2656⟩,⟨Z3690,(R Z7253 u82 82),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z731 15),Z4818,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R (R Z5676 u38 38) u112 112),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u113 Z2956 113),Z6600,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3918,(R Z7642 u94 94),Z3918,Z3918⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4178,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R (R (R Z5045 u76 76) u107 107) u124 124),Z1129,Z1129⟩,⟨(R u106 Z2181 106),Z5968,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3264,(R Z6919 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z315 15),(R Z4434 u38 38),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5185 u124 124),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 Z2518 49),Z6148,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3524,(R Z7127 u94 94),Z3524,Z3524⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4694 u112 112),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1503,Z5509,Z1503,Z1503⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6452 u94 94),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3741,(R Z7304 u85 85),Z3741,Z3741⟩⟩,⟨⟨(R u79 Z751 79),Z4882,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5724 u38 38),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z3013 u124 124),Z6708,(R Z3013 u124 124),(R Z3013 u124 124)⟩,⟨Z3998,(R Z7709 u94 94),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4231 u84 84) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5069 u84 84) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2313,Z6008,Z2313,Z2313⟩,⟨Z3321,(R Z6979 u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u40 Z368 40),Z4502,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1382,(R (R Z5231 u84 84) u112 112),Z1382,Z1382⟩,⟨(R u113 Z2538 113),(R Z6200 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3589,(R Z7187 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z647 79),Z4728,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5554 u38 38),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2815 63),(R Z6520 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3803,(R Z7350 u94 94),Z3803,Z3803⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4919 u76 76) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1922,(R (R Z5794 u38 38) u124 124),Z1922,Z1922⟩,⟨Z3124,(R Z6752 u82 82),Z3124,Z3124⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4326,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1285,Z5114,Z1285,Z1285⟩,⟨Z2364,(R (R Z6059 u70 70) u94 94),Z2364,Z2364⟩,⟨Z3378,(R Z7045 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z446 65),(R Z4546 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,(R Z5263 u84 84),Z1404,Z1404⟩,⟨(R u49 Z2596 49),Z6272,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3637,(R Z7228 u82 82),Z3637,Z3637⟩⟩,⟨⟨Z689,Z4763,Z689,Z689⟩,⟨Z1659,(R Z5586 u124 124),Z1659,Z1659⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6555,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,⟨Z3864,(R (R Z7440 u85 85) u94 94),Z3864,Z3864⟩⟩,⟨⟨Z888,(R Z4968 u76 76),Z888,Z888⟩,⟨Z2019,(R (R Z5816 u38 38) u124 124),Z2019,Z2019⟩,⟨Z3193,Z6815,Z3193,Z3193⟩,(R (R Z4088 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4144,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z979,(R Z5011 u76 76),Z979,Z979⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5890,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3249 127),(R (R (R Z6902 u70 70) u82 82) u85 85),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4392,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1305,(R (R Z5161 u38 38) u112 112),Z1305,Z1305⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6120,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3491,Z7106,Z3491,Z3491⟩⟩,⟨⟨(R u106 Z505 106),(R Z4644 u124 124),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1452,(R (R Z5307 u84 84) u112 112),Z1452,Z1452⟩,⟨(R Z2670 u36 36),Z6412,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3699,(R Z7269 u82 82),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z736 15),(R Z4824 u124 124),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1787 u36 36),(R Z5683 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2966,Z6616,Z2966,Z2966⟩,⟨Z3954,Z7649,Z3954,Z3954⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4186,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1154 u24 24),(R (R Z5051 u76 76) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2204,Z5982,Z2204,Z2204⟩,⟨(R u63 Z3268 63),(R Z6924 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4454 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1349,(R Z5190 u124 124),Z1349,Z1349⟩,⟨(R u113 Z2526 113),Z6167,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3542,Z7134,Z3542,Z3542⟩⟩,⟨⟨Z586,(R Z4704 u124 124),Z586,Z586⟩,⟨Z1510,Z5520,Z1510,Z1510⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6462,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3758,Z7324,Z3758,Z3758⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4899 u112 112) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1886,(R (R Z5739 u107 107) u112 112),Z1886,Z1886⟩,⟨(R u63 Z3025 63),(R Z6719 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z4014 u38 38),Z7740,(R Z4014 u38 38),(R Z4014 u38 38)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4240 u84 84) u112 112),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1256,Z5088,Z1256,Z1256⟩,⟨Z2321,Z6020,Z2321,Z2321⟩,⟨Z3326,(R Z6993 u70 70),Z3326,Z3326⟩⟩,⟨⟨Z406,Z4512,Z406,Z406⟩,⟨Z1392,(R Z5236 u84 84),Z1392,Z1392⟩,⟨(R u49 Z2543 49),(R Z6222 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3603,(R (R Z7192 u82 82) u85 85),Z3603,Z3603⟩⟩,⟨⟨(R u79 Z658 79),(R Z4737 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5558 u38 38),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2834 127),(R Z6532 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3828,Z7359,Z3828,Z3828⟩⟩,⟨⟨Z811,(R (R Z4924 u76 76) u84 84),Z811,Z811⟩,⟨(R u118 Z1967 118),(R (R Z5804 u38 38) u107 107),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u63 Z3140 63),(R Z6760 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨Z139,Z4340,Z139,Z139⟩,⟨Z1289,Z5127,Z1289,Z1289⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6064 u70 70),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3417,(R Z7052 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z452 65),(R Z4590 u38 38),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1408,(R Z5267 u84 84),Z1408,Z1408⟩,⟨(R u113 Z2621 113),(R Z6302 u85 85),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3644,(R Z7235 u82 82),Z3644,Z3644⟩⟩,⟨⟨Z694,(R Z4770 u84 84),Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5617 u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2920 49),Z6566,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3874,(R Z7487 u85 85),Z3874,Z3874⟩⟩,⟨⟨Z923,(R (R Z4977 u76 76) u124 124),Z923,Z923⟩,⟨(R Z2028 u104 104),(R Z5834 u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3200,Z6826,Z3200,Z3200⟩,(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4156 u38 38),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z986,(R (R (R Z5025 u38 38) u76 76) u112 112),Z986,Z986⟩,⟨(R u106 Z2171 106),Z5922,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3254 127),(R (R Z6907 u70 70) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4408 u112 112),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1317,(R Z5166 u107 107),Z1317,Z1317⟩,⟨(R Z2477 u44 44),(R Z6128 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3498,Z7115,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z517 15),(R Z4676 u107 107),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1470,(R Z5311 u84 84),Z1470,Z1470⟩,⟨(R u49 Z2712 49),Z6428,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3716,(R Z7289 u82 82),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z743 79),(R Z4857 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1798 100),Z5706,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2986 u42 42),Z6659,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3978,(R Z7688 u94 94),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4200 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1181 u85 85),(R Z5055 u76 76),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2214 u44 44),(R Z5988 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3272 63),(R (R Z6934 u70 70) u85 85),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4472,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,(R Z5211 u84 84),Z1364,Z1364⟩,⟨(R u113 Z2530 113),(R Z6182 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3557,(R Z7175 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R Z590 u44 44),(R Z4712 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1519,Z5531,Z1519,Z1519⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6490,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3763,Z7337,Z3763,Z3763⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4904 u76 76) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1899,(R Z5749 u112 112),Z1899,Z1899⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z6728 u70 70),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,⟨(R Z4026 u107 107),Z7765,(R Z4026 u107 107),(R Z4026 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4248 u84 84) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1262,Z5104,Z1262,Z1262⟩,⟨Z2343,(R Z6031 u70 70),Z2343,Z2343⟩,⟨Z3353,(R Z7035 u70 70),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z415 1),Z4524,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1396,(R (R Z5249 u38 38) u84 84),Z1396,Z1396⟩,⟨(R u49 Z2550 49),Z6243,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3615,(R (R Z7199 u82 82) u85 85),Z3615,Z3615⟩⟩,⟨⟨Z671,(R (R Z4747 u76 76) u112 112),Z671,Z671⟩,⟨Z1619,(R (R Z5573 u107 107) u112 112),Z1619,Z1619⟩,⟨(R u127 Z2847 127),Z6537,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3847,(R Z7411 u85 85),Z3847,Z3847⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4929 u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1983 40),(R Z5808 u38 38),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z3154 127),Z6767,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4354 u112 112),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1293,Z5135,Z1293,Z1293⟩,⟨Z2382,(R Z6079 u70 70),Z2382,Z2382⟩,⟨Z3434,Z7058,Z3434,Z3434⟩⟩,⟨⟨Z470,(R Z4604 u38 38),Z470,Z470⟩,⟨Z1412,(R (R Z5282 u38 38) u84 84),Z1412,Z1412⟩,⟨(R u113 Z2632 113),(R Z6312 u85 85),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3661,(R (R Z7240 u82 82) u94 94),Z3661,Z3661⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4776 u84 84),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5642 u107 107),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2932 49),Z6578,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3880,(R Z7578 u94 94),Z3880,Z3880⟩⟩,⟨⟨Z941,(R (R Z4989 u76 76) u124 124),Z941,Z941⟩,⟨(R u40 Z2040 40),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u118 Z3211 118),(R Z6836 u94 94),(R u118 Z3211 118),(R u118 Z3211 118)⟩,(R Z4112 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4170,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1038,(R (R Z5032 u76 76) u112 112),Z1038,Z1038⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5956 u70 70),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3258 127),(R (R Z6913 u70 70) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z300,(R Z4416 u124 124),Z300,Z300⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5179 u107 107) u112 112),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u49 Z2514 49),Z6136,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3510,(R Z7120 u94 94),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z525 15),(R Z4684 u107 107),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5445 u38 38),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2719 49),Z6440,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3735,(R Z7297 u85 85),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4874 u38 38) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5720 u38 38),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u106 Z2997 106),Z6672,(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3990,(R Z7694 u94 94),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4212 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1218 88),(R (R Z5064 u38 38) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2302,Z5994,Z2302,Z2302⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z6972 u70 70),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨Z353,Z4494,Z353,Z353⟩,⟨Z1371,(R Z5223 u84 84),Z1371,Z1371⟩,⟨(R u113 Z2534 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3575,(R Z7180 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z622 15),(R Z4720 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1525 u22 22),(R Z5540 u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u118 (R u86 Z2799 86) 118),(R Z6496 u94 94),(R u118 (R u86 Z2799 86) 118),(R u118 (R u86 Z2799 86) 118)⟩,⟨Z3793,(R Z7344 u94 94),Z3793,Z3793⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4912 u38 38) u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1912,(R (R Z5790 u38 38) u107 107),Z1912,Z1912⟩,⟨(R Z3094 u44 44),Z6744,(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4318,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1268,Z5110,Z1268,Z1268⟩,⟨Z2348,(R Z6040 u70 70),Z2348,Z2348⟩,⟨Z3372,(R Z7041 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z426 1),(R Z4538 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1400,(R Z5257 u84 84),Z1400,Z1400⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6252 u94 94),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3620,(R Z7223 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z684,Z4754,Z684,Z684⟩,⟨(R Z1631 u24 24),(R (R Z5582 u112 112) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2855,Z6546,Z2855,Z2855⟩,⟨Z3859,(R Z7425 u85 85),Z3859,Z3859⟩⟩,⟨⟨Z879,(R (R (R Z4935 u76 76) u84 84) u124 124),Z879,Z879⟩,⟨Z1993,(R (R (R Z5812 u38 38) u112 112) u124 124),Z1993,Z1993⟩,⟨(R u127 Z3166 127),Z6776,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4364 u124 124),Z194,Z194⟩,⟨Z1297,Z5140,Z1297,Z1297⟩,⟨(R u106 Z2392 106),(R Z6092 u70 70),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3456,(R Z7070 u85 85),Z3456,Z3456⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4614 u38 38) u124 124),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1421,(R (R Z5288 u84 84) u112 112),Z1421,Z1421⟩,⟨(R u113 Z2636 113),(R Z6338 u85 85),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3668,(R (R Z7247 u82 82) u94 94),Z3668,Z3668⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4783 u84 84),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5660,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2947 113),Z6588,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3884,Z7594,Z3884,Z3884⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z5000 u76 76) u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2083,Z5867,Z2083,Z2083⟩,⟨(R Z3226 u94 94),Z6878,(R Z3226 u94 94),(R Z3226 u94 94)⟩,(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4138,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,(R (R Z5008 u76 76) u112 112),Z973,Z973⟩,⟨(R u106 Z2115 106),(R Z5879 u70 70),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3242 63),(R Z6889 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z207 1),Z4378,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1302,(R Z5157 u38 38),Z1302,Z1302⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6108,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3467,(R Z7096 u94 94),Z3467,Z3467⟩⟩,⟨⟨Z502,(R Z4634 u112 112),Z502,Z502⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z5301 u84 84) u107 107) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2660,(R Z6406 u94 94),Z2660,Z2660⟩,⟨Z3691,(R Z7254 u82 82),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z732 15),(R Z4820 u107 107),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,(R Z5677 u38 38),Z1765,Z1765⟩,⟨(R u113 Z2958 113),Z6607,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3931,Z7643,Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4180,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1141,(R (R Z5047 u76 76) u112 112),Z1141,Z1141⟩,⟨(R u106 Z2182 106),(R Z5970 u85 85),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3265 63),(R Z6920 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4448 u107 107),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5187 u112 112),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 Z2520 49),Z6156,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3536,Z7128,Z3536,Z3536⟩⟩,⟨⟨Z567,(R Z4696 u112 112),Z567,Z567⟩,⟨Z1504,Z5510,Z1504,Z1504⟩,⟨(R u113 Z2738 113),Z6454,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3745,(R Z7306 u85 85),Z3745,Z3745⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4890 u107 107) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5728 u112 112),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z3018,(R Z6713 u70 70),Z3018,Z3018⟩,⟨Z4002,(R Z7720 u94 94),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4234 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1235,(R Z5070 u84 84),Z1235,Z1235⟩,⟨Z2314,Z6015,Z2314,Z2314⟩,⟨Z3323,(R (R Z6982 u70 70) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u88 Z385 88),Z4504,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1388,(R Z5232 u84 84),Z1388,Z1388⟩,⟨(R u113 Z2539 113),(R Z6204 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3591,(R (R Z7189 u82 82) u85 85),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z648 79),(R Z4730 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5555 u38 38) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2820 63),(R Z6522 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3823,(R Z7352 u94 94),Z3823,Z3823⟩⟩,⟨⟨(R u79 Z787 79),(R Z4920 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1923,(R Z5795 u38 38),Z1923,Z1923⟩,⟨(R u63 Z3127 63),(R (R Z6753 u82 82) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4328,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1286,Z5116,Z1286,Z1286⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6060 u70 70) u94 94),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3380,(R Z7047 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z447 65),(R Z4548 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1405,(R (R Z5264 u84 84) u112 112),Z1405,Z1405⟩,⟨(R u49 Z2597 49),Z6280,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3639,(R Z7229 u82 82),Z3639,Z3639⟩⟩,⟨⟨Z690,(R Z4764 u112 112),Z690,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5602 u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6556,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩,⟨Z3866,(R (R Z7441 u85 85) u94 94),Z3866,Z3866⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z4970 u38 38) u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2024 u104 104),(R (R Z5824 u107 107) u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3196,(R Z6818 u94 94),Z3196,Z3196⟩,(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4146,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z980,(R (R Z5021 u38 38) u76 76),Z980,Z980⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5914,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3250 127),(R (R Z6904 u70 70) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4400 u107 107),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1306,(R Z5162 u38 38),Z1306,Z1306⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6124,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3493,(R Z7107 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R Z506 u76 76),Z4646,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1455,(R (R (R Z5308 u84 84) u112 112) u124 124),Z1455,Z1455⟩,⟨(R Z2671 u36 36),Z6416,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3701,(R Z7279 u82 82),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z737 15),(R Z4834 u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1788 u36 36),Z5699,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2976,Z6618,Z2976,Z2976⟩,⟨(R Z3958 u112 112),Z7651,(R Z3958 u112 112),(R Z3958 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4188,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2210 u44 44),Z5984,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3269 63),(R Z6928 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4458,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1350,Z5191,Z1350,Z1350⟩,⟨(R u113 Z2527 113),Z6168,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3543,Z7144,Z3543,Z3543⟩⟩,⟨⟨(R Z587 u44 44),Z4706,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1512,Z5521,Z1512,Z1512⟩,⟨(R u118 (R u86 Z2789 86) 118),Z6464,(R u118 (R u86 Z2789 86) 118),(R u118 (R u86 Z2789 86) 118)⟩,⟨Z3759,(R Z7332 u94 94),Z3759,Z3759⟩⟩,⟨⟨Z758,(R Z4900 u112 112),Z758,Z758⟩,⟨(R Z1893 u38 38),(R (R Z5741 u107 107) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3037 63),(R (R Z6720 u70 70) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4016 u38 38),Z7745,(R Z4016 u38 38),(R Z4016 u38 38)⟩⟩⟩,⟨⟨⟨Z88,(R Z4242 u84 84),Z88,Z88⟩,⟨Z1257,Z5094,Z1257,Z1257⟩,⟨Z2329,Z6027,Z2329,Z2329⟩,⟨Z3327,(R Z6997 u70 70),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z408 1),(R Z4518 u38 38),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1393,(R (R Z5243 u84 84) u112 112),Z1393,Z1393⟩,⟨(R u49 Z2544 49),(R Z6231 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3604,(R (R Z7193 u82 82) u85 85),Z3604,Z3604⟩⟩,⟨⟨(R u79 Z659 79),(R Z4738 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5562 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2837 127),Z6534,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3830,Z7361,Z3830,Z3830⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4925 u76 76) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R (R Z5805 u38 38) u107 107) u124 124),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z3151 127),(R Z6761 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4348 u107 107),Z141,Z141⟩,⟨Z1290,(R Z5129 u38 38),Z1290,Z1290⟩,⟨(R u106 Z2379 106),(R Z6067 u70 70),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3418,Z7055,Z3418,Z3418⟩⟩,⟨⟨Z455,(R Z4592 u38 38),Z455,Z455⟩,⟨Z1409,(R (R Z5277 u38 38) u84 84),Z1409,Z1409⟩,⟨(R u113 Z2622 113),(R (R Z6307 u85 85) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3647,(R Z7237 u82 82),Z3647,Z3647⟩⟩,⟨⟨Z695,(R Z4772 u84 84),Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5619 u38 38) u107 107),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2921 49),Z6567,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3875,(R Z7567 u94 94),Z3875,Z3875⟩⟩,⟨⟨Z934,(R Z4978 u76 76),Z934,Z934⟩,⟨Z2029,(R Z5835 u124 124),Z2029,Z2029⟩,⟨(R Z3201 u54 54),(R Z6829 u94 94),(R Z3201 u54 54),(R Z3201 u54 54)⟩,(R (R Z4106 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4160,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,(R (R Z5026 u38 38) u76 76),Z990,Z990⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5930,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3255 127),(R (R Z6908 u70 70) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4410,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1318,Z5167,Z1318,Z1318⟩,⟨(R u49 Z2509 49),Z6130,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3500,Z7117,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4678 u107 107) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1471,(R (R Z5312 u84 84) u124 124),Z1471,Z1471⟩,⟨(R u49 Z2713 49),Z6434,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3719,(R Z7291 u82 82),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z744 79),(R Z4868 u38 38),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1817 u107 107),(R Z5707 u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2987,Z6660,Z2987,Z2987⟩,⟨Z3980,(R Z7689 u94 94),Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4206 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5059 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2295,Z5990,Z2295,Z2295⟩,⟨(R u63 Z3273 63),(R (R Z6936 u70 70) u85 85),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4478 u38 38),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,(R (R Z5218 u84 84) u112 112),Z1366,Z1366⟩,⟨(R u113 Z2531 113),(R Z6184 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3559,(R Z7176 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4714 u112 112) u124 124),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1521 u22 22),(R Z5533 u38 38),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u118 (R u86 Z2795 86) 118),Z6492,(R u118 (R u86 Z2795 86) 118),(R u118 (R u86 Z2795 86) 118)⟩,⟨Z3764,Z7339,Z3764,Z3764⟩⟩,⟨⟨(R u15 Z762 15),(R Z4907 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1900,(R Z5750 u124 124),Z1900,Z1900⟩,⟨Z3073,(R Z6731 u82 82),Z3073,Z3073⟩,⟨(R Z4028 u107 107),Z7767,(R Z4028 u107 107),(R Z4028 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4250 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1264,(R Z5106 u38 38),Z1264,Z1264⟩,⟨Z2344,(R Z6032 u70 70),Z2344,Z2344⟩,⟨Z3355,(R Z7037 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z421 1),(R Z4532 u107 107),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1397,(R (R Z5254 u84 84) u112 112),Z1397,Z1397⟩,⟨(R u49 Z2551 49),Z6244,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3616,(R Z7215 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z677,(R Z4748 u76 76),Z677,Z677⟩,⟨(R Z1628 u24 24),(R Z5574 u107 107),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 Z2849 127),Z6538,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3848,(R (R Z7412 u85 85) u94 94),Z3848,Z3848⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4931 u76 76) u84 84) u107 107),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1984 40),(R (R Z5809 u38 38) u124 124),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u127 Z3162 127),(R Z6768 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4356 u112 112),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1294,(R Z5136 u124 124),Z1294,Z1294⟩,⟨Z2383,(R Z6080 u70 70),Z2383,Z2383⟩,⟨Z3437,Z7064,Z3437,Z3437⟩⟩,⟨⟨Z471,(R (R Z4606 u38 38) u112 112),Z471,Z471⟩,⟨Z1413,(R (R (R Z5283 u38 38) u84 84) u124 124),Z1413,Z1413⟩,⟨(R u113 Z2633 113),(R Z6316 u85 85),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3663,(R (R Z7242 u82 82) u94 94),Z3663,Z3663⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4780 u84 84) u112 112),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1712,(R Z5654 u38 38),Z1712,Z1712⟩,⟨(R u113 Z2940 113),Z6580,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3881,(R Z7585 u94 94),Z3881,Z3881⟩⟩,⟨⟨Z943,(R Z4991 u76 76),Z943,Z943⟩,⟨(R u40 Z2050 40),(R (R Z5859 u107 107) u112 112),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u118 Z3214 118),(R Z6838 u94 94),(R u118 Z3214 118),(R u118 Z3214 118)⟩,(R (R Z4116 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4172,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1044 u22 22),(R (R Z5034 u76 76) u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5960,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3260 127),(R (R Z6914 u70 70) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4418,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5180 u107 107),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u49 Z2515 49),Z6139,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3517,(R Z7122 u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4688 u107 107) u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1496 u94 94),(R Z5462 u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2724 u54 54),Z6446,(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3737,(R Z7299 u85 85),Z3737,Z3737⟩⟩,⟨⟨(R u79 Z748 79),(R Z4875 u38 38),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5721 u38 38) u112 112),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2998,Z6692,Z2998,Z2998⟩,⟨Z3992,(R Z7696 u94 94),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4218 u38 38) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5065 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2303,Z5996,Z2303,Z2303⟩,⟨Z3317,(R Z6973 u70 70),Z3317,Z3317⟩⟩,⟨⟨Z354,Z4496,Z354,Z354⟩,⟨Z1375,(R Z5224 u84 84),Z1375,Z1375⟩,⟨(R u113 Z2535 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3578,(R Z7182 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z634 15),(R Z4722 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1526 u22 22),Z5541,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u118 Z2800 118),(R Z6499 u94 94),(R u118 Z2800 118),(R u118 Z2800 118)⟩,⟨Z3794,(R Z7345 u94 94),Z3794,Z3794⟩⟩,⟨⟨(R u15 Z766 15),(R Z4916 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1918,(R Z5791 u38 38),Z1918,Z1918⟩,⟨(R Z3095 u44 44),Z6745,(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4320,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1274,(R Z5111 u112 112),Z1274,Z1274⟩,⟨Z2351,(R Z6052 u70 70),Z2351,Z2351⟩,⟨Z3373,(R (R Z7042 u82 82) u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z434 65),(R Z4540 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,(R (R Z5259 u38 38) u84 84),Z1401,Z1401⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6256,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3632,(R Z7224 u82 82),Z3632,Z3632⟩⟩,⟨⟨Z685,Z4756,Z685,Z685⟩,⟨(R u88 Z1649 88),(R Z5583 u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2859,Z6547,Z2859,Z2859⟩,⟨Z3860,(R Z7431 u85 85),Z3860,Z3860⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4936 u76 76) u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2003,(R (R Z5813 u38 38) u112 112),Z2003,Z2003⟩,⟨Z3175,Z6778,Z3175,Z3175⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4366,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1298,(R Z5144 u112 112),Z1298,Z1298⟩,⟨(R u106 Z2393 106),(R Z6098 u70 70),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3458,(R (R Z7071 u85 85) u94 94),Z3458,Z3458⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4616 u38 38) u124 124),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5289 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2645,(R Z6340 u85 85),Z2645,Z2645⟩,⟨Z3670,(R Z7248 u82 82),Z3670,Z3670⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4799,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5661 u124 124),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2952 113),Z6590,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3885,(R Z7633 u94 94),Z3885,Z3885⟩⟩,⟨⟨(R Z966 u84 84),(R Z5001 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2096,(R Z5868 u124 124),Z2096,Z2096⟩,⟨(R u63 Z3233 63),Z6880,(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4140,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z974,(R Z5009 u76 76),Z974,Z974⟩,⟨(R Z2135 u107 107),Z5882,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u63 Z3247 63),(R Z6891 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4386 u38 38),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1303,(R (R Z5159 u38 38) u107 107),Z1303,Z1303⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6112 u85 85),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3488,Z7097,Z3488,Z3488⟩⟩,⟨⟨(R u106 Z503 106),(R Z4636 u112 112),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R Z5303 u84 84) u112 112),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2665,(R Z6408 u94 94),Z2665,Z2665⟩,⟨Z3692,(R Z7256 u82 82),Z3692,Z3692⟩⟩,⟨⟨(R u15 Z733 15),(R Z4822 u112 112),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1783,(R (R Z5678 u38 38) u124 124),Z1783,Z1783⟩,⟨Z2961,Z6608,Z2961,Z2961⟩,⟨(R Z3938 u38 38),Z7644,(R Z3938 u38 38),(R Z3938 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4182 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1142,(R (R Z5049 u76 76) u124 124),Z1142,Z1142⟩,⟨(R u106 Z2187 106),Z5978,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3266 63),(R (R Z6921 u70 70) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4450,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1341,(R (R Z5188 u112 112) u124 124),Z1341,Z1341⟩,⟨(R u49 Z2524 49),Z6160,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3539,Z7129,Z3539,Z3539⟩⟩,⟨⟨Z576,Z4698,Z576,Z576⟩,⟨Z1506,Z5518,Z1506,Z1506⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6456,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3746,Z7320,Z3746,Z3746⟩⟩,⟨⟨(R u79 Z754 79),(R Z4894 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,(R Z5730 u124 124),Z1871,Z1871⟩,⟨(R u63 Z3023 63),(R (R Z6714 u70 70) u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z4006,(R Z7727 u94 94),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4236 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1236,(R (R Z5071 u84 84) u124 124),Z1236,Z1236⟩,⟨Z2318,Z6016,Z2318,Z2318⟩,⟨Z3324,(R (R Z6989 u70 70) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u88 Z396 88),(R Z4508 u124 124),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1389,(R Z5234 u84 84),Z1389,Z1389⟩,⟨(R u113 Z2540 113),(R Z6212 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3596,(R (R Z7190 u82 82) u85 85),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z656 79),(R Z4732 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5556 u38 38),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2821 63),(R Z6524 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3826,Z7354,Z3826,Z3826⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4922 u76 76) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u118 Z1956 118),(R (R Z5802 u38 38) u107 107),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u63 Z3128 63),(R Z6755 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4334 u38 38),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1287,(R Z5121 u107 107),Z1287,Z1287⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6062 u70 70),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3412,(R Z7049 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z449 65),Z4550,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1406,(R Z5265 u84 84),Z1406,Z1406⟩,⟨(R u49 Z2598 49),Z6284,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3641,(R Z7230 u82 82),Z3641,Z3641⟩⟩,⟨⟨Z691,Z4765,Z691,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5606 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6558,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,⟨Z3868,(R Z7450 u85 85),Z3868,Z3868⟩⟩,⟨⟨Z917,(R (R Z4975 u76 76) u112 112),Z917,Z917⟩,⟨(R Z2025 u104 104),(R Z5828 u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3198 u54 54),Z6819,(R Z3198 u54 54),(R Z3198 u54 54)⟩,(R (R Z4098 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4148,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z984,(R (R (R Z5023 u38 38) u76 76) u107 107),Z984,Z984⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5915,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3251 127),(R (R Z6905 u70 70) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4404,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1307,(R (R Z5163 u38 38) u124 124),Z1307,Z1307⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6125 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3495,Z7108,Z3495,Z3495⟩⟩,⟨⟨Z512,Z4648,Z512,Z512⟩,⟨Z1464,(R (R Z5309 u84 84) u112 112),Z1464,Z1464⟩,⟨(R (R Z2695 u84 84) u124 124),Z6420,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3703,(R Z7282 u82 82),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z741 15),(R Z4840 u38 38),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1789 u36 36),(R Z5702 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2978,Z6620,Z2978,Z2978⟩,⟨(R Z3974 u76 76),Z7682,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨Z35,(R Z4194 u84 84),Z35,Z35⟩,⟨(R u88 Z1162 88),(R (R Z5053 u76 76) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2211 u44 44),(R Z5986 u94 94),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3270 63),(R Z6929 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4466,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1356,(R Z5192 u124 124),Z1356,Z1356⟩,⟨(R u113 Z2528 113),(R Z6172 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3553,Z7151,Z3553,Z3553⟩⟩,⟨⟨(R Z588 u44 44),Z4708,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1513,(R Z5528 u112 112),Z1513,Z1513⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6472,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,⟨Z3760,Z7333,Z3760,Z3760⟩⟩,⟨⟨(R u15 Z759 15),(R Z4901 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1894 u38 38),(R Z5747 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3057 127),(R Z6721 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4018,Z7747,Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4244 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1259,Z5102,Z1259,Z1259⟩,⟨Z2338,Z6028,Z2338,Z2338⟩,⟨Z3328,(R Z6998 u70 70),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z411 1),(R Z4520 u38 38),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1394,(R (R Z5245 u84 84) u124 124),Z1394,Z1394⟩,⟨(R u49 Z2545 49),(R Z6232 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3613,(R (R Z7194 u82 82) u85 85),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z660 79),(R Z4740 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5563,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2840 127),Z6535,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3832,Z7392,Z3832,Z3832⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4926 u76 76) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,(R (R Z5806 u38 38) u107 107),Z1977,Z1977⟩,⟨(R u127 Z3152 127),(R Z6763 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4054 u76 76) u84 84)⟩⟩,⟨⟨⟨Z158,Z4350,Z158,Z158⟩,⟨Z1291,Z5130,Z1291,Z1291⟩,⟨(R u106 Z2380 106),(R Z6068 u70 70),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3420,Z7056,Z3420,Z3420⟩⟩,⟨⟨Z459,(R (R Z4598 u38 38) u107 107),Z459,Z459⟩,⟨Z1410,(R (R (R Z5279 u38 38) u84 84) u107 107),Z1410,Z1410⟩,⟨(R u113 Z2623 113),(R (R Z6308 u85 85) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3649,(R (R Z7238 u82 82) u94 94),Z3649,Z3649⟩⟩,⟨⟨Z704,(R Z4773 u84 84),Z704,Z704⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5620 u38 38),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2929 49),Z6568,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3878,Z7575,Z3878,Z3878⟩⟩,⟨⟨Z935,(R Z4980 u76 76),Z935,Z935⟩,⟨(R u40 Z2038 40),Z5836,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z3203 u54 54),(R Z6831 u94 94),(R Z3203 u54 54),(R Z3203 u54 54)⟩,(R (R Z4108 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4166 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z995 u24 24),(R (R (R Z5027 u38 38) u76 76) u124 124),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5938,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3256 127),(R (R Z6909 u70 70) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4412,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1324,(R Z5168 u112 112),Z1324,Z1324⟩,⟨(R u49 Z2510 49),Z6131,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3505,(R Z7118 u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4680 u107 107) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1492,Z5428,Z1492,Z1492⟩,⟨(R u49 Z2717 49),Z6436,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3722,(R Z7295 u85 85),Z3722,Z3722⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4872 u38 38) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5717 u38 38),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2989 u42 42),Z6664,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨(R Z3982 u84 84),(R Z7691 u94 94),(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4208 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5061 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2300,Z5991,Z2300,Z2300⟩,⟨(R u63 Z3274 63),(R Z6959 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4480 u38 38),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,(R (R Z5220 u84 84) u124 124),Z1369,Z1369⟩,⟨(R u113 Z2532 113),(R Z6186 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3560,(R (R Z7177 u82 82) u94 94),Z3560,Z3560⟩⟩,⟨⟨Z618,(R (R Z4716 u112 112) u124 124),Z618,Z618⟩,⟨(R Z1522 u22 22),(R Z5538 u112 112),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u118 (R u86 Z2797 86) 118),(R Z6494 u94 94),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,⟨Z3765,Z7340,Z3765,Z3765⟩⟩,⟨⟨(R u15 Z763 15),(R Z4909 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1901,Z5751,Z1901,Z1901⟩,⟨Z3082,Z6736,Z3082,Z3082⟩,⟨Z4030,Z7793,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4314,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1265,Z5107,Z1265,Z1265⟩,⟨Z2345,(R (R Z6034 u70 70) u82 82),Z2345,Z2345⟩,⟨Z3357,(R (R Z7038 u82 82) u85 85),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z423 1),Z4534,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1398,(R Z5255 u84 84),Z1398,Z1398⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6246,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3618,(R (R Z7216 u82 82) u94 94),Z3618,Z3618⟩⟩,⟨⟨Z678,(R (R Z4749 u76 76) u124 124),Z678,Z678⟩,⟨Z1629,(R Z5577 u112 112),Z1629,Z1629⟩,⟨(R u127 Z2850 127),Z6539,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3854,(R (R Z7423 u85 85) u94 94),Z3854,Z3854⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4933 u76 76) u84 84) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1989,(R Z5810 u38 38),Z1989,Z1989⟩,⟨(R u127 Z3163 127),Z6769,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4068 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4358,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1295,Z5137,Z1295,Z1295⟩,⟨Z2384,(R Z6087 u70 70),Z2384,Z2384⟩,⟨Z3439,Z7065,Z3439,Z3439⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4608 u38 38) u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1414,(R (R Z5284 u38 38) u84 84),Z1414,Z1414⟩,⟨(R u113 Z2634 113),(R Z6328 u85 85),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3665,(R (R Z7244 u82 82) u94 94),Z3665,Z3665⟩⟩,⟨⟨(R Z720 u94 94),(R Z4781 u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5655,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2943 113),Z6586,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3882,(R Z7587 u94 94),Z3882,Z3882⟩⟩,⟨⟨Z961,(R (R Z4993 u38 38) u76 76),Z961,Z961⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5863 u112 112),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u118 Z3217 118),Z6844,(R u118 Z3217 118),(R u118 Z3217 118)⟩,(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4174 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1046 u22 22),(R Z5035 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5962 u82 82),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3261 127),(R (R Z6916 u70 70) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4420,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1337 u94 94),(R Z5182 u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u49 Z2516 49),Z6140,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3521,(R Z7124 u94 94),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z550 79),(R Z4690 u107 107),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z5475 u38 38) u107 107),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6448,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3738,(R Z7301 u85 85),Z3738,Z3738⟩⟩,⟨⟨(R u79 Z749 79),Z4878,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5722 u38 38),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u106 Z3001 106),Z6700,(R u106 Z3001 106),(R u106 Z3001 106)⟩,⟨Z3994,(R Z7702 u94 94),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4220 u38 38) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5067 u84 84) u107 107),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2304,Z5998,Z2304,Z2304⟩,⟨Z3318,(R Z6974 u70 70),Z3318,Z3318⟩⟩,⟨⟨Z364,(R Z4498 u112 112),Z364,Z364⟩,⟨Z1376,(R (R Z5226 u38 38) u84 84),Z1376,Z1376⟩,⟨(R u113 Z2536 113),(R Z6194 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3579,(R Z7184 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z645 79),(R Z4724 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1553,(R Z5551 u38 38),Z1553,Z1553⟩,⟨Z2806,(R Z6500 u94 94),Z2806,Z2806⟩,⟨Z3797,(R Z7347 u94 94),Z3797,Z3797⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4917 u76 76) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1919,(R (R Z5792 u38 38) u112 112),Z1919,Z1919⟩,⟨(R Z3096 u44 44),(R Z6748 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4322,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1282,Z5112,Z1282,Z1282⟩,⟨Z2352,(R Z6054 u70 70),Z2352,Z2352⟩,⟨Z3375,(R Z7043 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z437 65),Z4542,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1402,(R Z5260 u84 84),Z1402,Z1402⟩,⟨Z2594,Z6260,Z2594,Z2594⟩,⟨Z3633,(R Z7226 u82 82),Z3633,Z3633⟩⟩,⟨⟨Z686,(R Z4759 u38 38),Z686,Z686⟩,⟨(R u88 Z1650 88),(R Z5584 u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u40 Z2865 40),Z6548,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3861,(R (R Z7434 u85 85) u94 94),Z3861,Z3861⟩⟩,⟨⟨(R Z886 u22 22),(R Z4955 u76 76),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z2015,(R (R Z5814 u38 38) u124 124),Z2015,Z2015⟩,⟨Z3177,(R (R Z6782 u85 85) u94 94),Z3177,Z3177⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4368,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1299,Z5145,Z1299,Z1299⟩,⟨Z2394,(R Z6099 u70 70),Z2394,Z2394⟩,⟨Z3460,(R Z7072 u85 85),Z3460,Z3460⟩⟩,⟨⟨(R Z485 u42 42),(R Z4618 u38 38),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R (R Z1442 u84 84) u124 124),(R (R Z5290 u84 84) u124 124),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2647,(R Z6348 u85 85),Z2647,Z2647⟩,⟨Z3686,(R Z7249 u82 82),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z727 15),(R Z4809 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5662,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2953 113),Z6592,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3886,(R Z7639 u94 94),Z3886,Z3886⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5003 u38 38) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2104 u42 42),(R (R Z5869 u112 112) u124 124),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3235 63),Z6882,(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4132⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24716 ok24716)
