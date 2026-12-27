import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s32075 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 945857082321043512) (lf 57349)) (node (lf 121508719730837) (lf 9664692240) (lf 121508719730837) (lf 121508719730837)) (node (lf 12027736550504854511682) (lf 963875880890449984) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852679251) (lf 1044957722384859206) (lf 7852679251) (lf 7852679251))) (node (node (lf 1188963496369373188) (lf 89619862355984) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10846928735012479320070) (lf 10201464856) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 62127843434513) (lf 1004423672310235144) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056315) (lf 9002749775282748817420) (lf 2056315) (lf 2056315))) (node (node (lf 13892706439) (lf 107214061568046) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176664227982) (lf 837765199477293102) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 67626206978131) (lf 909832139095752740) (lf 67626206978131) (lf 67626206978131)) (node (lf 3326211) (lf 891802890870849572) (lf 3326211) (lf 3326211))) (node (node (lf 14429659287) (lf 117660831416406) (lf 14429659287) (lf 14429659287)) (node (lf 67623924949035) (lf 864786794288775214) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 122609640030256) (lf 942183) (lf 942183)) (node (lf 3359035) (lf 6936804527508742930474) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3539313) (lf 7453376421863937851452) (lf 1597575)) (node (lf 1269911) (lf 8043708236831480463376) (lf 1269911) (lf 1269911)) (node (lf 13960265864) (lf 981897975981359182) (lf 13960265864) (lf 13960265864)) (node (lf 2007157) (lf 1004423677276291154) (lf 2007157) (lf 2007157))) (node (node (lf 2885787659) (lf 89620399128600) (lf 2885787659) (lf 2885787659)) (node (lf 8486322024707295297670) (lf 9150512885654113337368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618214931) (lf 105012756250636) (lf 50033618214931) (lf 50033618214931)) (node (lf 14020102025499227422780) (lf 7674692288364302270476) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 114908697059465) (lf 1597552) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089973376620322978) (lf 1376380) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029675210) (lf 105014500917286) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391763) (lf 828752497295687716) (lf 3391763) (lf 3391763))) (node (node (lf 84628054252200188107194376) (lf 5756068777307456864272) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35738222026781) (lf 123157785346106) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 1004423675128807474) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 101159633616944) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 111056580591684) (lf 4630683653)) (node (lf 4362346521) (lf 756690509505986584) (lf 4362346521) (lf 4362346521)) (node (lf 14832771275) (lf 119855089844314) (lf 14832771275) (lf 14832771275)) (node (lf 16577880279) (lf 666607514862911496) (lf 16577880279) (lf 16577880279))) (node (node (lf 1206980094371930122) (lf 95668787241006) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1400875) (lf 1008898685977493532) (lf 1400875) (lf 1400875)) (node (lf 16443400341) (lf 1004396185324437524) (lf 16443400341) (lf 16443400341)) (node (lf 2056439) (lf 7748371182666264117268) (lf 2056439) (lf 2056439))) (node (node (lf 5570453523) (lf 1116999922186387510) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669479) (lf 113260972867662) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 1044940128051331110) (lf 14832853149) (lf 14832853149)) (node (lf 3490079) (lf 7748542328248197529636) (lf 3490079) (lf 3490079))) (node (node (lf 3959660571) (lf 7084252365015470014480) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 123159664394326) (lf 1564855) (lf 1564855)) (node (lf 66528037642343) (lf 891816085010505788) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342673) (lf 111055641018416) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9597689991) (lf 10939924496) (lf 1099005860212703320) (lf 9597689991)) (node (lf 303139) (lf 1116985076766146584) (lf 303139) (lf 303139)) (node (lf 43435743043599) (lf 1004392885984198664) (lf 43435743043599) (lf 43435743043599)) (node (lf 113643749955258445950943320) (lf 846751502642413576) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1286285) (lf 123158389915744) (lf 1286285) (lf 1286285)) (node (lf 12684927117) (lf 9150422815860589019164) (lf 12684927117) (lf 12684927117)) (node (lf 103367511432038939215052822) (lf 1004393987374891044) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8658034785) (lf 945837291111743508) (lf 8658034785) (lf 8658034785))) (node (node (lf 1243008891726479364) (lf 1008919577168183374) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 101717107875993) (lf 100067235512366) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332555800657) (lf 1004423674591936554) (lf 53332555800657) (lf 53332555800657)) (node (lf 3309867) (lf 91265371078694) (lf 3309867) (lf 3309867))) (node (node (lf 51129237069837) (lf 92368641425424) (lf 51129237069837) (lf 51129237069837)) (node (lf 1597507) (lf 8265105215404137693238) (lf 1597507) (lf 1597507)) (node (lf 7449731119) (lf 122609640030276) (lf 7449731119) (lf 7449731119)) (node (lf 3359067) (lf 134148203937840) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548869) (lf 3342691) (lf 909828285704781880) (lf 548869)) (node (lf 8117414157133615939724) (lf 9150404794865009737744) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14430101703) (lf 1008911877164236864) (lf 14430101703) (lf 14430101703)) (node (lf 8255332403) (lf 111057050468426) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268778631) (lf 878297595049787416) (lf 10268778631) (lf 10268778631)) (node (lf 100617059377319) (lf 819738702581776408) (lf 100617059377319) (lf 100617059377319)) (node (lf 1513271052884099088) (lf 860277698176778252) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8255266907) (lf 76970377740300) (lf 8255266907) (lf 8255266907))) (node (node (lf 9346855575561) (lf 12483584058) (lf 9346855575561) (lf 9346855575561)) (node (lf 62125695688721) (lf 1008901985317683246) (lf 62125695688721) (lf 62125695688721)) (node (lf 50033349713947) (lf 945860936114782244) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 990882084149395492) (lf 3211529) (lf 3211529))) (node (node (lf 14429642887) (lf 119859854573658) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124557991190806554) (lf 9150593962542034059310) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990887) (lf 122610311200816) (lf 1990887) (lf 1990887)) (node (lf 3375425) (lf 891806189405896746) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 3309941) (lf 7748542341442337062972) (lf 1335443)) (node (lf 1237135) (lf 8265105194513416765456) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 1008919574550937678) (lf 1663051) (lf 1663051)) (node (lf 1675407239156768868) (lf 122610311200856) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 11476770955) (lf 92369916755996) (lf 11476770955) (lf 11476770955)) (node (lf 101716168335497) (lf 9150566928849641881624) (lf 101716168335497) (lf 101716168335497)) (node (lf 12470512453668770955282) (lf 1004418175020449804) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1056879) (lf 936825693676273676) (lf 1056879) (lf 1056879))) (node (node (lf 720655664502898824) (lf 16644595832) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1499191) (lf 100066833334326) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 860288695038050342) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293461) (lf 7674692301558441803812) (lf 3293461) (lf 3293461))) (node (node (lf 88520954912905) (lf 6715299469142098378768) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559227) (lf 113262583201856) (lf 12953559227) (lf 12953559227)) (node (lf 6912794663) (lf 105015709040696) (lf 6912794663) (lf 6912794663)) (node (lf 3293511) (lf 101160975794224) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 1098992666072973380) (lf 11074084997)) (node (lf 6510092321) (lf 8043483061248158040088) (lf 6510092321) (lf 6510092321)) (node (lf 14832722061) (lf 1117015861212676192) (lf 14832722061) (lf 14832722061)) (node (lf 16577650871) (lf 738665111585325064) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940491) (lf 1376323) (lf 9731940491) (lf 9731940491)) (node (lf 90068884532267569981440010) (lf 95667980976156) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16376283284) (lf 1004403881905946644) (lf 16376283284) (lf 16376283284)) (node (lf 2023647) (lf 828743699055116308) (lf 2023647) (lf 2023647))) (node (node (lf 12013707411) (lf 102265521045562) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1008923975550238806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 93464864096298) (lf 15101304989) (lf 15101304989)) (node (lf 3227941) (lf 8117504231320823922724) (lf 3227941) (lf 3227941))) (node (node (lf 10537361555) (lf 9150287701274697891856) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 123159932829786) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712016103) (lf 1004423675799896124) (lf 16712016103) (lf 16712016103)) (node (lf 3342675) (lf 120952453627952) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208351879) (lf 837759150552727568) (lf 11208351879) (lf 11208351879)) (node (lf 1351843) (lf 7084333434206809341976) (lf 1351843) (lf 1351843)) (node (lf 114912858267791) (lf 1004400582565707784) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905775554745) (lf 936823495189987336) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3154239499) (lf 136352529449080) (lf 3154239499) (lf 3154239499)) (node (lf 103365502861452) (lf 9150449837458353291292) (lf 103365502861452) (lf 103365502861452)) (node (lf 1108007568553951382) (lf 90166329212964) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8657838145) (lf 7674593222366639472676) (lf 8657838145) (lf 8657838145))) (node (node (lf 86321931657349) (lf 1117005968225271886) (lf 86321931657349) (lf 86321931657349)) (node (lf 136902151184553) (lf 117659421818926) (lf 136902151184553) (lf 136902151184553)) (node (lf 106390194929471084095471648) (lf 122607492284464) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522863) (lf 846767993974652966) (lf 3522863) (lf 3522863))) (node (node (lf 51131384569869) (lf 7895990169053459496976) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 1116992771199991862) (lf 680003) (lf 680003)) (node (lf 131407076245678) (lf 120959097602116) (lf 131407076245678) (lf 131407076245678)) (node (lf 3539291) (lf 891810587452407858) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 945857082723811384) (lf 77978150488493595035746308)) (node (lf 778273) (lf 837748703044780048) (lf 778273) (lf 778273)) (node (lf 14430036103) (lf 105561438683200) (lf 14430036103) (lf 14430036103)) (node (lf 16443662547) (lf 1099000918181838922) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268778629) (lf 878304192119652376) (lf 10268778629) (lf 10268778629)) (node (lf 127005875314855) (lf 7896071238244798824472) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027448465) (lf 860280996711710732) (lf 14027448465) (lf 14027448465)) (node (lf 16846315707) (lf 1044912086343614476) (lf 16846315707) (lf 16846315707))) (node (node (lf 26939175837705) (lf 13825761358) (lf 26939175837705) (lf 26939175837705)) (node (lf 32439284424723) (lf 12215189558) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357895706) (lf 1004423674189283364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 801730898189238308) (lf 3178765) (lf 3178765))) (node (node (lf 31337759285257) (lf 1117015863829921888) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393243) (lf 105565330604086) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990819) (lf 1004403883919212594) (lf 1990819) (lf 1990819)) (node (lf 3506497) (lf 936842186887659562) (lf 3506497) (lf 3506497)))) (node (node (node (lf 872488965) (lf 3424633) (lf 945859281747066940) (lf 872488965)) (node (lf 1826959) (lf 8265123208911926280208) (lf 1826959) (lf 1826959)) (node (lf 12175328513094792527882) (lf 981902374027870294) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147479) (lf 1099000919389798492) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476885643) (lf 819744752848519196) (lf 11476885643) (lf 11476885643)) (node (lf 128105521160357) (lf 1008889887736987672) (lf 128105521160357) (lf 128105521160357)) (node (lf 16309248211) (lf 1044940126306500620) (lf 16309248211) (lf 16309248211)) (node (lf 974959) (lf 1098955282677530636) (lf 974959) (lf 974959))) (node (node (lf 936836693155233928) (lf 878307492667850806) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 65424633258007) (lf 927847087629516864) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725718605853) (lf 122606687125542) (lf 68725718605853) (lf 68725718605853)) (node (lf 3473689) (lf 936838887815807012) (lf 3473689) (lf 3473689))) (node (node (lf 6789122479188201341064) (lf 8264825971336519286800) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105565801365660) (lf 12885819456) (lf 105565801365660) (lf 105565801365660)) (node (lf 15638257831) (lf 1004417078461595704) (lf 15638257831) (lf 15638257831)) (node (lf 3260747) (lf 103358656905264) (lf 3260747) (lf 3260747)))) (node (node (node (lf 738671712145571973) (lf 1597475) (lf 127550328864836) (lf 738671712145571973)) (node (lf 15100813469) (lf 11275534360) (lf 15100813469) (lf 15100813469)) (node (lf 1712269) (lf 122608834625599) (lf 1712269) (lf 1712269)) (node (lf 66528440295513) (lf 74771354484744) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1155211) (lf 107214867333178) (lf 1155211) (lf 1155211)) (node (lf 102816082649227) (lf 105563585773596) (lf 102816082649227) (lf 102816082649227)) (node (lf 48934106587207) (lf 1004411578487455764) (lf 48934106587207) (lf 48934106587207)) (node (lf 1827007) (lf 990873288056373268) (lf 1827007) (lf 1827007))) (node (node (lf 12013756563) (lf 1008911880586788928) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 1117012565630582874) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 860290894329774122) (lf 778331) (lf 778331)) (node (lf 3162407) (lf 9002956954059747770404) (lf 3162407) (lf 3162407))) (node (node (lf 12550627475) (lf 819747500822282256) (lf 12550627475) (lf 12550627475)) (node (lf 141300197728441) (lf 136354475212896) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449960523) (lf 122608834625604) (lf 7449960523) (lf 7449960523)) (node (lf 3490135) (lf 936859778536783920) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13356032135) (lf 927848735286345744) (lf 13356032135) (lf 13356032135)) (node (lf 1351717) (lf 9150368770466037219352) (lf 1351717) (lf 1351717)) (node (lf 8781650092566125297862) (lf 1004406080123928584) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905641238713) (lf 738667307924226060) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5301985295) (lf 11678277678) (lf 5301985295) (lf 5301985295)) (node (lf 91277957943850287122169870) (lf 8043744272225569259548) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332287348761) (lf 860288694903832612) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303889002688) (lf 6936741473815424745508) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 702645114753925252) (lf 981902377450422358) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1116998273120780456) (lf 11677958190) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1153045214564941984) (lf 103360468844592) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227955) (lf 1044926379994939430) (lf 3227955) (lf 3227955))) (node (node (lf 103914386186389) (lf 102264245534736) (lf 103914386186389) (lf 103914386186389)) (node (lf 178127595151426) (lf 9150449853951027707962) (lf 178127595151426) (lf 178127595151426)) (node (lf 13577380161132323209296) (lf 134153237332036) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3375457) (lf 8560235103986494619698) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 936852081955340348) (lf 1335429)) (node (lf 1319063) (lf 864770300809052176) (lf 1319063) (lf 1319063)) (node (lf 14027382921) (lf 963883577471844430) (lf 14027382921) (lf 14027382921)) (node (lf 16846315731) (lf 1004423677142073424) (lf 16846315731) (lf 16846315731))) (node (node (lf 11342585993) (lf 963859940656201752) (lf 11342585993) (lf 11342585993)) (node (lf 6715398561535624495238) (lf 864774699660869656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15101206673) (lf 1004400582834143244) (lf 15101206673) (lf 15101206673)) (node (lf 68727329235005) (lf 7674674273965792755724) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 82209907429036952849072140) (lf 14631329882) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 133603213631667) (lf 14362673238) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139035) (lf 1098968476817285156) (lf 138003542139035) (lf 138003542139035)) (node (lf 3326221) (lf 6936804524210208047140) (lf 3326221) (lf 3326221))) (node (node (lf 84626873552489231146975240) (lf 136352529055856) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150620029082) (lf 136351656640566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258149) (lf 1004413779524010034) (lf 7047258149) (lf 7047258149)) (node (lf 3195205) (lf 936846584397054000) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 945864778902454340) (lf 1409392645)) (node (lf 2214830097) (lf 9150593946049359642640) (lf 2214830097) (lf 2214830097)) (node (lf 13893197963) (lf 9150593984532266614870) (lf 13893197963) (lf 13893197963)) (node (lf 16712130803) (lf 6789032397843495747592) (lf 16712130803) (lf 16712130803))) (node (node (lf 1155085) (lf 1008895937198424092) (lf 1155085) (lf 1155085)) (node (lf 1044936279962468516) (lf 864783497901375516) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 133605361344659) (lf 860277698713649172) (lf 133605361344659) (lf 133605361344659)) (node (lf 2105591) (lf 738671705970737172) (lf 2105591) (lf 2105591))) (node (node (lf 5570207763) (lf 1008913531129298998) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 1116998271979421760) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305051) (lf 1004418176765280294) (lf 15101305051) (lf 15101305051)) (node (lf 3490077) (lf 7674737337554715590692) (lf 3490077) (lf 3490077))) (node (node (lf 828750302635278472) (lf 6420169578360718196752) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516151) (lf 123159127523406) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 1044957721445335096) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 990895278289027120) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617368583) (lf 878287698908119056) (lf 1098989367538155594) (lf 2617368583)) (node (lf 12953329809) (lf 963862689435271192) (lf 12953329809) (lf 12953329809)) (node (lf 44535523139655) (lf 1004379691844468744) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528306077753) (lf 6936804508817045258248) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1187981) (lf 117660831776854) (lf 1187981) (lf 1187981)) (node (lf 1400997) (lf 10469900316) (lf 1400997) (lf 1400997)) (node (lf 48934106488855) (lf 122605479329812) (lf 48934106488855) (lf 48934106488855)) (node (lf 8658067569) (lf 7305757411287486660628) (lf 8658067569) (lf 8658067569))) (node (node (lf 1220629) (lf 1116999922857476160) (lf 1220629) (lf 1220629)) (node (lf 1405189058262908952) (lf 123156577615968) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1827035) (lf 1004411579963850794) (lf 1827035) (lf 1827035)) (node (lf 3162411) (lf 828753594659766310) (lf 3162411) (lf 3162411))) (node (node (lf 14698373275) (lf 963862688898400272) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231151800) (lf 16644014200) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584211051) (lf 114362027737156) (lf 7584211051) (lf 7584211051)) (node (lf 3227993) (lf 1044949469739221040) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13745036271621) (lf 1008913528579162128) (lf 13745036271621) (lf 13745036271621)) (node (lf 11342749829) (lf 113259898847256) (lf 11342749829) (lf 11342749829)) (node (lf 8781650092016033906830) (lf 1004411577682149384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153058410315284664) (lf 7674584201973245181964) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13892722831) (lf 927848737299611694) (lf 13892722831) (lf 13892722831)) (node (lf 131403384938639) (lf 85770229383196) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549291054346977304) (lf 105014366863396) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3260675) (lf 801730896981262372) (lf 3260675) (lf 3260675))) (node (node (lf 5838921751) (lf 117658683834454) (lf 5838921751) (lf 5838921751)) (node (lf 1116998273120665752) (lf 7084387489496965791790) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 876645) (lf 14965833776) (lf 876645) (lf 876645)) (node (lf 3424567) (lf 93463052156970) (lf 3424567) (lf 3424567))) (node (node (lf 103914654638229) (lf 119856431841296) (lf 103914654638229) (lf 103914654638229)) (node (lf 1459221259480481796) (lf 8043708263219759530048) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 111225898279995991730552880) (lf 1004417079401119814) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3490145) (lf 846777890921480248) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90117) (lf 3228003) (lf 101160975892536) (lf 90117)) (node (lf 6936696433977169445004) (lf 7084369458605781860368) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027664488512300269574) (lf 9150548936441364922432) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852679219) (lf 1099000917913403462) (lf 7852679219) (lf 7852679219))) (node (node (lf 1188963496839159812) (lf 107212048400400) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 10847144912193109418018) (lf 136349643374616) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 62128917192721) (lf 1044957718224109576) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389615731) (lf 747674509863337996) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892968591) (lf 1116999921649516590) (lf 13892968591) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 864786797241565230) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626206978123) (lf 1004413778584485924) (lf 67626206978123) (lf 67626206978123)) (node (lf 3350935) (lf 936838887815643172) (lf 3350935) (lf 3350935))) (node (node (lf 12282159251) (lf 1008926174237950042) (lf 12282159251) (lf 12282159251)) (node (lf 67623924949019) (lf 8265105211006091182126) (lf 67623924949019) (lf 67623924949019)) (node (lf 942187) (lf 6376063024) (lf 942187) (lf 942187)) (node (lf 3506491) (lf 828755795830571050) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3178869) (lf 7748524327043827548220) (lf 1204363)) (node (lf 1269903) (lf 9150512881256066826256) (lf 1269903) (lf 1269903)) (node (lf 127557309087880) (lf 9150566958536455831630) (lf 127557309087880) (lf 127557309087880)) (node (lf 13724936103172250681444) (lf 1044957723190165586) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5033271307) (lf 107212585173016) (lf 5033271307) (lf 5033271307)) (node (lf 101716168335525) (lf 8043744270026546003992) (lf 101716168335525) (lf 101716168335525)) (node (lf 12470512453668972421186) (lf 76972189843468) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 14020088513050675216444) (lf 7748479264659274694668) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88520417976457) (lf 16643981347) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089971177395601554) (lf 864791195288076342) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8191345281055680184474) (lf 122606686961702) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178773) (lf 8117396144929766834212) (lf 3178773) (lf 3178773))) (node (node (lf 84122774184073) (lf 756688309945827344) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311931) (lf 12483166266) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274567) (lf 1044957721042681906) (lf 7047274567) (lf 7047274567)) (node (lf 3162439) (lf 891813885987192880) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 114355115524164) (lf 4630814725)) (node (lf 6509830169) (lf 85772107743256) (lf 6509830169) (lf 6509830169)) (node (lf 1712331) (lf 1117012562677792858) (lf 1712331) (lf 1712331)) (node (lf 16577880247) (lf 738665108900970504) (lf 16577880247) (lf 16577880247))) (node (node (lf 1206980094170578948) (lf 107214062026798) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 10994520702000933650442) (lf 92369446633500) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16443482261) (lf 122605479002132) (lf 16443482261) (lf 16443482261)) (node (lf 2056431) (lf 738671708655091732) (lf 2056431) (lf 2056431))) (node (node (lf 82814444134824463330082835) (lf 927843788759089210) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 100617327796375) (lf 1117005968560816206) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 1044957720237375526) (lf 14832853149) (lf 14832853149)) (node (lf 3522847) (lf 909817290588504100) (lf 3522847) (lf 3522847))) (node (node (lf 6107144219) (lf 8043483056850111528976) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 14362214486) (lf 1564847) (lf 1564847)) (node (lf 66528037642341) (lf 1004417078730031164) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162451) (lf 114354578554928) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10134560903) (lf 13087408144) (lf 10134560903) (lf 10134560903)) (node (lf 319523) (lf 92369178296344) (lf 319523) (lf 319523)) (node (lf 100949364644900102929465358) (lf 860278797419986952) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 113643749955258445950812216) (lf 936823494653018120) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1171471) (lf 11275624560) (lf 1171471) (lf 1171471)) (node (lf 1548453) (lf 7600923335263932383260) (lf 1548453) (lf 1548453)) (node (lf 118211661586583) (lf 860280998322323492) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658034753) (lf 909808494495481876) (lf 8658034753) (lf 8658034753))) (node (node (lf 86321931657363) (lf 1008919579315667022) (lf 86321931657363) (lf 86321931657363)) (node (lf 136901614297257) (lf 102266258800686) (lf 136901614297257) (lf 136901614297257)) (node (lf 106390194929471084095537232) (lf 1044957720505810986) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3326251) (lf 1098969576328527910) (lf 3326251) (lf 3326251))) (node (node (lf 33537050976269) (lf 95667175669776) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 963870383332311094) (lf 565315) (lf 565315)) (node (lf 16040911055) (lf 12818513988) (lf 16040911055) (lf 16040911055)) (node (lf 3391835) (lf 1099005860212703280) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 90119) (lf 3178857) (lf 936849883469054008) (lf 90119)) (node (lf 8117414155484147122316) (lf 7084387473004291375120) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503843527) (lf 9150593972437638709312) (lf 15503843527) (lf 15503843527)) (node (lf 7718199347) (lf 122609103208522) (lf 7718199347) (lf 7718199347))) (node (node (lf 11342520455) (lf 10939990040) (lf 11342520455) (lf 11342520455)) (node (lf 96218610196615) (lf 7084387477402337886232) (lf 96218610196615) (lf 96218610196615)) (node (lf 12396716473473078771728) (lf 1004392886252634124) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8255266875) (lf 936825693676109836) (lf 8255266875) (lf 8255266875))) (node (node (lf 26939175854093) (lf 13087752250) (lf 26939175854093) (lf 26939175854093)) (node (lf 62126769446929) (lf 95668786823214) (lf 62126769446929) (lf 62126769446929)) (node (lf 67626072629275) (lf 1004418176631062564) (lf 67626072629275) (lf 67626072629275)) (node (lf 3260681) (lf 1044925280483147812) (lf 3260681) (lf 3260681))) (node (node (lf 14429905047) (lf 1117012567442522202) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648939) (lf 1116988373153480750) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892547) (lf 127558314950704) (lf 1892547) (lf 1892547)) (node (lf 3408193) (lf 936842186350690346) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3252619) (lf 909830484728037436) (lf 1597587)) (node (lf 1564823) (lf 963849492611383312) (lf 1564823) (lf 1564823)) (node (lf 58829979639883) (lf 1117005965339525198) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712114419) (lf 127558314950744) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624254603) (lf 107213659275292) (lf 13624254603) (lf 13624254603)) (node (lf 128105521160359) (lf 981868289972715544) (lf 128105521160359) (lf 128105521160359)) (node (lf 14698602707) (lf 76972190007308) (lf 14698602707) (lf 14698602707)) (node (lf 1056863) (lf 945832893065232396) (lf 1056863) (lf 1056863))) (node (node (lf 7674566190327676371080) (lf 1335420) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339772796967) (lf 1116992774421282870) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 1004403883113906214) (lf 1810525) (lf 1810525)) (node (lf 3326229) (lf 846766895805202468) (lf 3326229) (lf 3326229))) (node (node (lf 101715631349909) (lf 7084234350616960499728) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115557187741) (lf 117660629778496) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040927463) (lf 122607895085112) (lf 16040927463) (lf 16040927463)) (node (lf 3342663) (lf 990893079265738800) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 3473791) (lf 115454627168324) (lf 10000375941)) (node (lf 10805813401) (lf 8264843990133075312664) (lf 10805813401) (lf 10805813401)) (node (lf 1663117) (lf 136347764326512) (lf 1663117) (lf 1663117)) (node (lf 9150697582724241866934) (lf 8117306057544056471560) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731940491) (lf 1597608) (lf 9731940491) (lf 9731940491)) (node (lf 12550791339) (lf 6862972507520915324956) (lf 12550791339) (lf 12550791339)) (node (lf 134155184259220) (lf 1004406080929234964) (lf 134155184259220) (lf 134155184259220)) (node (lf 2023615) (lf 846758097833033748) (lf 2023615) (lf 2023615))) (node (node (lf 14161191059) (lf 107214866972730) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 117659019378774) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810589) (lf 122606955397162) (lf 1810589) (lf 1810589)) (node (lf 3260709) (lf 8560226089090658467876) (lf 3260709) (lf 3260709))) (node (node (lf 10537361547) (lf 702640715028725776) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288176160) (lf 14630649946) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15638257833) (lf 1044940129527726140) (lf 15638257833) (lf 15638257833)) (node (lf 3359063) (lf 127550328700976) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355835527) (lf 864780748316999696) (lf 13355835527) (lf 13355835527)) (node (lf 1368227) (lf 7895990173451506008088) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 860288693024784392) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905775456441) (lf 8117504215927661133832) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5301723147) (lf 11275624572) (lf 5301723147) (lf 5301723147)) (node (lf 1433647) (lf 7896134290838605381660) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 122606552743972) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249018081) (lf 747687704002871332) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537345173) (lf 1117005970372755534) (lf 10537345173) (lf 10537345173)) (node (lf 136902151184537) (lf 123156980039726) (lf 136902151184537) (lf 136902151184537)) (node (lf 106390194929471083827036192) (lf 105015708942384) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3244337) (lf 846767995316830246) (lf 3244337) (lf 3244337))) (node (node (lf 85837127663781805736280084) (lf 9150368766067990708240) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 7600923351756606799930) (lf 1630403) (lf 1630403)) (node (lf 62129856913489) (lf 122610311200836) (lf 62129856913489) (lf 62129856913489)) (node (lf 3277149) (lf 945853783786160178) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 990893079266000952) (lf 1106053)) (node (lf 778267) (lf 7600923328666862616592) (lf 778267) (lf 778267)) (node (lf 15503777927) (lf 1116998269026631744) (lf 15503777927) (lf 15503777927)) (node (lf 16443662515) (lf 1004418179583852624) (lf 16443662515) (lf 16443662515))) (node (node (lf 11342520453) (lf 864780748853870616) (lf 11342520453) (lf 11342520453)) (node (lf 100617059360903) (lf 8265006119719660945432) (lf 100617059360903) (lf 100617059360903)) (node (lf 123709085573265) (lf 1004396184787566604) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846119099) (lf 801717704049704972) (lf 16846119099) (lf 16846119099))) (node (node (lf 44531361882121) (lf 13826023502) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920813158002606098) (lf 12483625018) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733439179) (lf 1044940127917113380) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195149) (lf 7305712384087305895972) (lf 3195149) (lf 3195149))) (node (node (lf 48929945329673) (lf 1117015860944044099) (lf 48929945329673) (lf 48929945329673)) (node (lf 102816351084699) (lf 117659958689846) (lf 102816351084699) (lf 102816351084699)) (node (lf 133056343589026) (lf 105015306387506) (lf 133056343589026) (lf 133056343589026)) (node (lf 3522881) (lf 846774590507466800) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1044938474623008828) (lf 1409359877)) (node (lf 8191210140627507527822) (lf 981863891120898064) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519691862294538) (lf 9150566962934502342742) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121147447) (lf 1099005867393450088) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624369291) (lf 864780749122306076) (lf 13624369291) (lf 13624369291)) (node (lf 128104447385737) (lf 1116976278525575192) (lf 128104447385737) (lf 128104447385737)) (node (lf 14698569875) (lf 1044957718492545036) (lf 14698569875) (lf 14698569875)) (node (lf 909407) (lf 936825694213242892) (lf 909407) (lf 909407))) (node (node (lf 936836693155217544) (lf 927841589735833654) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 65424633159703) (lf 963875884648546368) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057693) (lf 1004411579695415334) (lf 68725987057693) (lf 68725987057693)) (node (lf 3490073) (lf 945846087204765732) (lf 3490073) (lf 3490073))) (node (node (lf 720660063086346376) (lf 684626315713904656) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564735) (lf 136352327729216) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 1004418177973239864) (lf 16040911047) (lf 16040911047)) (node (lf 3293515) (lf 891816085010481200) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1105927) (lf 123158389325859) (lf 134148203937860) (lf 1105927)) (node (lf 10805780625) (lf 819747501359153176) (lf 10805780625) (lf 10805780625)) (node (lf 1810573) (lf 14965997631) (lf 1810573) (lf 1810573)) (node (lf 70926621122665) (lf 74772696662024) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9731940485) (lf 105564391891008) (lf 9731940485) (lf 9731940485)) (node (lf 837765199679471754) (lf 117658213859356) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 65426915254355) (lf 1004413777510744084) (lf 65426915254355) (lf 65426915254355)) (node (lf 9445859000902036996286) (lf 1044916484390125588) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161240211) (lf 105564055928896) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 119858042732634) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 1004406082405629994) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 990882084149723172) (lf 3211559) (lf 3211559))) (node (node (lf 14698111123) (lf 837761899331797008) (lf 14698111123) (lf 14698111123)) (node (lf 141300197728417) (lf 15033401440) (lf 141300197728417) (lf 141300197728417)) (node (lf 8255266891) (lf 111063492804676) (lf 8255266891) (lf 8255266891)) (node (lf 3539287) (lf 111056580591664) (lf 3539287) (lf 3539287)))) (node (node (node (lf 7305658333200028598407) (lf 963877532305375248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 160531180961796) (lf 100065759117336) (lf 160531180961796) (lf 160531180961796)) (node (lf 8191291231262545068174) (lf 105012487815176) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303956185273) (lf 6789140486433576091660) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9731956875) (lf 11677491246) (lf 9731956875) (lf 9731956875)) (node (lf 91277957943850287122137102) (lf 981870488190664732) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 66526426882073) (lf 1004403882979688484) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162371) (lf 7305676355290286866468) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 981902379597906006) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780440) (lf 6863008546213539004462) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 9445746397716005126304) (lf 122608163455024) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277107) (lf 936839987864404006) (lf 3277107) (lf 3277107))) (node (node (lf 121506572230805) (lf 105562780467216) (lf 121506572230805) (lf 121506572230805)) (node (lf 178125514752004) (lf 927843786141843514) (lf 178125514752004) (lf 178125514752004)) (node (lf 13577380161132323209264) (lf 134148203995204) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3408225) (lf 846777889579302968) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 945859281344299068) (lf 1597573)) (node (lf 1319055) (lf 9150449830861283524624) (lf 1319055) (lf 1319055)) (node (lf 15637995657) (lf 9150548944137946316878) (lf 15637995657) (lf 15637995657)) (node (lf 16846315699) (lf 1044957723055947856) (lf 16846315699) (lf 16846315699))) (node (node (lf 11342651529) (lf 963877532842246168) (lf 11342651529) (lf 11342651529)) (node (lf 8486322024707362447522) (lf 7896134288639582126104) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15101206673) (lf 860288693293219852) (lf 15101206673) (lf 15101206673)) (node (lf 14020102025499227619420) (lf 828739303156154380) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 82209907429036952849072136) (lf 15033720928) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 133602945163411) (lf 15033761888) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003407855819) (lf 1099000915631702052) (lf 138003407855819) (lf 138003407855819)) (node (lf 3457297) (lf 7305739405685070168100) (lf 3457297) (lf 3457297))) (node (node (lf 84628054252200188107210772) (lf 10939760752) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150619963546) (lf 12214829110) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564549) (lf 1004417078058942514) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 97862440861744) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 108857557303364) (lf 2483134469)) (node (lf 4362346525) (lf 1008885489690476560) (lf 4362346525) (lf 4362346525)) (node (lf 14698504331) (lf 1117010363386036310) (lf 14698504331) (lf 14698504331)) (node (lf 16712130791) (lf 630578719186059272) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887580933094851559428) (lf 1008913529384468508) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1044928033423917192) (lf 927833892684677148) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8929206034056095482002) (lf 1004392886789505044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2105583) (lf 6567779561946705330196) (lf 2105583) (lf 2105583))) (node (node (lf 5570224147) (lf 100066497790006) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957911) (lf 105564391571520) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305051) (lf 122606687289382) (lf 15101305051) (lf 15101305051)) (node (lf 3522845) (lf 7748524313849688014884) (lf 3522845) (lf 3522845))) (node (node (lf 828750302635262088) (lf 85771570872336) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 516143) (lf 13825343566) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 1099000916973879352) (lf 15503777959) (lf 15503777959)) (node (lf 3490127) (lf 1044938474622779440) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4764917767) (lf 92369916657680) (lf 1044949469739286608) (lf 4764917767)) (node (lf 15100813457) (lf 981877087944785944) (lf 15100813457) (lf 15100813457)) (node (lf 61028331806795) (lf 860268901815189512) (lf 61028331806795) (lf 61028331806795)) (node (lf 66528305946681) (lf 7674674271766769500168) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537246853) (lf 119858043052122) (lf 10537246853) (lf 10537246853)) (node (lf 12684976269) (lf 136349911810076) (lf 12684976269) (lf 12684976269)) (node (lf 47834326425623) (lf 1004423673115541524) (lf 47834326425623) (lf 47834326425623)) (node (lf 8658067553) (lf 846758099712180244) (lf 8658067553) (lf 8658067553))) (node (node (lf 15944596496403) (lf 963883580894396494) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115288719529) (lf 136350717116528) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827031) (lf 1004413778987139114) (lf 1827031) (lf 1827031)) (node (lf 3195179) (lf 846767993437683750) (lf 3195179) (lf 3195179))) (node (node (lf 8043618171440365453450) (lf 1008898685172187152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9445602264933595545760) (lf 7896071254737473241142) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584211047) (lf 122609505796164) (lf 7584211047) (lf 7584211047)) (node (lf 3277145) (lf 115454627168304) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9739988966106397196292) (lf 89619862257680) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 92370051022980) (lf 117657945423896) (lf 92370051022980) (lf 92370051022980)) (node (lf 1712209) (lf 1004413776705437704) (lf 1712209) (lf 1712209)) (node (lf 1121531563521933496) (lf 7748371178268217606156) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11745222795) (lf 963877534318641198) (lf 11745222795) (lf 11745222795)) (node (lf 855780147877691534) (lf 1116978477817331740) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1549304248486510616) (lf 122606552907812) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3285391) (lf 828752495148138532) (lf 3285391) (lf 3285391))) (node (node (lf 10268893331) (lf 117660831318102) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 7896071250339426730030) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 122609103093808) (lf 942181) (lf 942181)) (node (lf 3506487) (lf 936842186350526506) (lf 3506487) (lf 3506487))) (node (node (lf 121506840682637) (lf 123154966773776) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 927847084676726848) (lf 1630279) (lf 1630279)) (node (lf 13577380161131920359472) (lf 1004418178912763974) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3514795) (lf 8117414170323392626744) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3260771) (lf 990893079265837112) (lf 155653)) (node (lf 8117288054694580748428) (lf 7896026197850478526480) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736546106338197510) (lf 8265123235300205346880) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986896979) (lf 1004417079669555274) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731907719) (lf 878287699444989976) (lf 9731907719) (lf 9731907719)) (node (lf 10847144907794593103878) (lf 10201563160) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1513271053890756686) (lf 1099000913752653832) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8389615707) (lf 828739301008605196) (lf 8389615707) (lf 8389615707))) (node (node (lf 7600842263877932630150) (lf 12215148598) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737416622097) (lf 927837192024866862) (lf 35737416622097) (lf 35737416622097)) (node (lf 51133398212635) (lf 936853736860024868) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490055) (lf 945846087204601892) (lf 3490055) (lf 3490055))) (node (node (lf 14429642899) (lf 1008926176385433690) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 963865985285799982) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876579) (lf 14965997616) (lf 876579) (lf 876579)) (node (lf 3522875) (lf 846770192997908522) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3195253) (lf 891816086218522684) (lf 1335435)) (node (lf 1564827) (lf 927820696397660176) (lf 1564827) (lf 1564827)) (node (lf 15570878600) (lf 981897976786665550) (lf 15570878600) (lf 15570878600)) (node (lf 1675405039932162148) (lf 1098993765584617535) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 2885804043) (lf 1116999920173121560) (lf 2885804043) (lf 2885804043)) (node (lf 92919941079177) (lf 963853890657894424) (lf 92919941079177) (lf 92919941079177)) (node (lf 12470404365078690807826) (lf 122604942295052) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 14020102025498824769596) (lf 846753701665669132) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 114908697043081) (lf 16644333688) (lf 114908697043081) (lf 114908697043081)) (node (lf 1089973376418857106) (lf 927841590071377974) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675162) (lf 860285396503117862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195157) (lf 8560118002699601379364) (lf 3195157) (lf 3195157))) (node (node (lf 101715094462613) (lf 6420151563962208682000) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723570860061) (lf 136351925076026) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 1099000916571226162) (lf 7047274535) (lf 7047274535)) (node (lf 3211591) (lf 909828284765110320) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 990906273405468740) (lf 9463472261)) (node (lf 4362346513) (lf 6862891440528599253016) (lf 4362346513) (lf 4362346513)) (node (lf 14027415693) (lf 1117015860944175200) (lf 14027415693) (lf 14027415693)) (node (lf 16577781975) (lf 6936714436824497684488) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206980094371930116) (lf 1376291) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 10994736874783047434250) (lf 1116985077034582044) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16376365266) (lf 1004400583371014164) (lf 16376365266) (lf 16376365266)) (node (lf 2056415) (lf 747678907909849108) (lf 2056415) (lf 2056415))) (node (node (lf 10134659219) (lf 963877535123947578) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 113260972965966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843421) (lf 1098983323579875366) (lf 1843421) (lf 1843421)) (node (lf 3178789) (lf 7748569349845961801764) (lf 3178789) (lf 3178789))) (node (node (lf 6107127827) (lf 8264843985735028801552) (lf 6107127827) (lf 6107127827)) (node (lf 1581121) (lf 136353804124246) (lf 1581121) (lf 1581121)) (node (lf 1621357445551800420) (lf 1004418178241675324) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3195219) (lf 115454224400432) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11208302727) (lf 819744752043212816) (lf 11208302727) (lf 11208302727)) (node (lf 352291) (lf 95667712540696) (lf 352291) (lf 352291)) (node (lf 100949364644900102929432590) (lf 1004393985495842824) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 113643749955258445145505848) (lf 74772696825864) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3154255887) (lf 13087604848) (lf 3154255887) (lf 3154255887)) (node (lf 1351821) (lf 8265006121918684200988) (lf 1351821) (lf 1351821)) (node (lf 1108007568553951430) (lf 1004396186398179364) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8657969249) (lf 747687701318516772) (lf 8657969249) (lf 8657969249))) (node (node (lf 10268876947) (lf 113260637323342) (lf 10268876947) (lf 10268876947)) (node (lf 136901614297241) (lf 105564793733166) (lf 136901614297241) (lf 136901614297241)) (node (lf 106389051217826615441096736) (lf 1098971775352168490) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3359023) (lf 6936777503711955402790) (lf 3359023) (lf 3359023))) (node (node (lf 51129237020685) (lf 6715398548333900709904) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 9150566945342316298294) (lf 581699) (lf 581699)) (node (lf 16040911023) (lf 6376063044) (lf 16040911023) (lf 16040911023)) (node (lf 3440987) (lf 828760192534904882) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155655) (lf 3211625) (lf 8560226100085774745656) (lf 155655)) (node (lf 8117414157133615890572) (lf 7600896307069098344464) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13893165191) (lf 1008911877969543232) (lf 13893165191) (lf 13893165191)) (node (lf 16577896691) (lf 1004423676739420234) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731907717) (lf 13087473688) (lf 9731907717) (lf 9731907717)) (node (lf 127005338443943) (lf 837753101896597528) (lf 127005338443943) (lf 127005338443943)) (node (lf 1712335) (lf 860278797688422412) (lf 1712335) (lf 1712335)) (node (lf 8255135803) (lf 76971719917580) (lf 8255135803) (lf 8255135803))) (node (node (lf 26939175854089) (lf 12886237248) (lf 26939175854089) (lf 26939175854089)) (node (lf 1369129474381430800) (lf 1116988376374771758) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 104575551798932480008470554) (lf 105014367027236) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3293449) (lf 1098968476816900132) (lf 3293449) (lf 3293449))) (node (node (lf 7896026202252887867526) (lf 123158389456992) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916399648923) (lf 95665834033198) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892515) (lf 134148203995184) (lf 1892515) (lf 1892515)) (node (lf 3440961) (lf 945849385739649066) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 3277175) (lf 8117477222917199183932) (lf 7158066364012550996100)) (node (lf 1826967) (lf 9150548910053085855760) (lf 1826967) (lf 1826967)) (node (lf 50033081278475) (lf 113258020077646) (lf 50033081278475) (lf 50033081278475)) (node (lf 16645005554) (lf 134155384815704) (lf 16645005554) (lf 16645005554))) (node (node (lf 11476787339) (lf 10940022812) (lf 11476787339) (lf 11476787339)) (node (lf 128104447402121) (lf 1008889886931681304) (lf 128104447402121) (lf 128104447402121)) (node (lf 16309215443) (lf 122604942458892) (lf 16309215443) (lf 16309215443)) (node (lf 1007711) (lf 76971720081420) (lf 1007711) (lf 1007711))) (node (node (lf 936828446616682632) (lf 1597564) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 30239992635415) (lf 864793394311331898) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057755) (lf 860290894061338662) (lf 68725987057755) (lf 68725987057755)) (node (lf 3375385) (lf 8117414159328276348964) (lf 3375385) (lf 3375385))) (node (node (lf 101715094446217) (lf 7600743184681767469072) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685107357) (lf 119859653066816) (lf 12685107357) (lf 12685107357)) (node (lf 16577798375) (lf 1004411580903374904) (lf 16577798375) (lf 16577798375)) (node (lf 3162443) (lf 1044936275599491120) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 1098993765584617540) (lf 11074117765)) (node (lf 10805813393) (lf 702645113075236888) (lf 10805813393) (lf 10805813393)) (node (lf 1810641) (lf 122606552866852) (lf 1810641) (lf 1810641)) (node (lf 2039929) (lf 828737101985349640) (lf 2039929) (lf 2039929))) (node (node (lf 10537246859) (lf 100066833752118) (lf 10537246859) (lf 10537246859)) (node (lf 11745452171) (lf 100066027552796) (lf 11745452171) (lf 11745452171)) (node (lf 16376365204) (lf 105013293121556) (lf 16376365204) (lf 16376365204)) (node (lf 1958111) (lf 81368424251412) (lf 1958111) (lf 1958111))) (node (node (lf 12013723795) (lf 927847087293972544) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1117010366607327318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1004400584847409194) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 9002947946860493013028) (lf 3309861) (lf 3309861))) (node (node (lf 12550643867) (lf 783718703803252752) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268019740704) (lf 136354072559706) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16712016041) (lf 1044957721713770556) (lf 16712016041) (lf 16712016041)) (node (lf 3424599) (lf 134148203774000) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208417415) (lf 878307490117713936) (lf 11208417415) (lf 11208417415)) (node (lf 1400995) (lf 8264925054926368129048) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 1004403881100640264) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303956283625) (lf 666609713886167052) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3154239495) (lf 13087604860) (lf 3154239495) (lf 3154239495)) (node (lf 26941189349415) (lf 8043708243428550230044) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798001593970114710) (lf 860285396368900132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018049) (lf 8560036937906308562980) (lf 17249018049) (lf 17249018049))) (node (node (lf 10268876933) (lf 113260637421646) (lf 10268876933) (lf 10268876933)) (node (lf 136901614182553) (lf 11677859886) (lf 136901614182553) (lf 136901614182553)) (node (lf 1153045214564942032) (lf 122607894986800) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162419) (lf 936839987327434790) (lf 3162419) (lf 3162419))) (node (node (lf 85837127663781805736280076) (lf 783705508321542160) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 8265006138411358617658) (lf 1663171) (lf 1663171)) (node (lf 62129856913457) (lf 127556167467076) (lf 62129856913457) (lf 62129856913457)) (node (lf 3342685) (lf 97862441009202) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1044936275599753272) (lf 1138821)) (node (lf 86441664369572614215221262) (lf 7896071233846752313360) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 8043744299713359953998) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577880275) (lf 114355585351760) (lf 16577880275) (lf 16577880275))) (node (node (lf 92919001391241) (lf 878307490654584856) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875364007) (lf 864774698855563288) (lf 127005875364007) (lf 127005875364007)) (node (lf 1843409) (lf 105012756086796) (lf 1843409) (lf 1843409)) (node (lf 138004951417018) (lf 6936804511016068513804) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 44533509398541) (lf 14362894422) (lf 44533509398541) (lf 44533509398541)) (node (lf 11289920815357025861650) (lf 12886278208) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003542139091) (lf 1044957720103157796) (lf 138003542139091) (lf 138003542139091)) (node (lf 3260685) (lf 7748434241857140441124) (lf 3260685) (lf 3260685))) (node (node (lf 48932092846101) (lf 1117015865977405536) (lf 48932092846101) (lf 48932092846101)) (node (lf 7010609527555859234970) (lf 123157516910646) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852597349) (lf 122607492431922) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 97861098684464) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 909835981346619460) (lf 2483101701)) (node (lf 1318945) (lf 9150566924451595370512) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 981902374833176662) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986667575) (lf 6051162634893771505672) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624500363) (lf 927831143905607708) (lf 13624500363) (lf 13624500363)) (node (lf 128105521160329) (lf 783718704608559132) (lf 128105521160329) (lf 128105521160329)) (node (lf 16309182611) (lf 1098955282677751820) (lf 16309182611) (lf 16309182611)) (node (lf 115457138689183988937637950) (lf 8117504218126684389388) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1204243) (lf 963870386754863158) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 1008911880922333248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567305453124927516) (lf 1004413778718703654) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3375389) (lf 90165859614756) (lf 3375389) (lf 3375389))) (node (node (lf 828750302635278484) (lf 9150269686876188377104) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 532543) (lf 12885917760) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 105015709204536) (lf 16040911015) (lf 16040911015)) (node (lf 3342667) (lf 936852081955274800) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2617319431) (lf 878285499884830736) (lf 945866978328461386) (lf 2617319431)) (node (lf 12953329817) (lf 864783497632940056) (lf 12953329817) (lf 12953329817)) (node (lf 120960239353996) (lf 134155384815679) (lf 120960239353996) (lf 120960239353996)) (node (lf 70926621122649) (lf 990866690986606600) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10537279629) (lf 113262785265742) (lf 10537279629) (lf 10537279629)) (node (lf 12684976293) (lf 119857237147676) (lf 12684976293) (lf 12684976293)) (node (lf 48934106587159) (lf 1004417076045676564) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105473) (lf 801722102096216084) (lf 2105473) (lf 2105473))) (node (node (lf 14161436819) (lf 107215269527616) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136281) (lf 123156577517664) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 105014769516586) (lf 778319) (lf 778319)) (node (lf 3309863) (lf 1044925280483475492) (lf 3309863) (lf 3309863))) (node (node (lf 12550627467) (lf 864783497096069136) (lf 12550627467) (lf 12550627467)) (node (lf 141300197695649) (lf 16643981424) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181262891) (lf 111057050353732) (lf 7181262891) (lf 7181262891)) (node (lf 3178841) (lf 114355115524144) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1122313) (lf 981891930814890000) (lf 1122313) (lf 1122313)) (node (lf 160535408844834) (lf 102264782405656) (lf 160535408844834) (lf 160535408844834)) (node (lf 8781650092566125297806) (lf 122604673859592) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153058410315284712) (lf 6936714439023520940044) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9731956871) (lf 13087653934) (lf 9731956871) (lf 9731956871)) (node (lf 96218744414351) (lf 9150566931048665137180) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526963769369) (lf 860290893927120932) (lf 66526963769369) (lf 66526963769369)) (node (lf 3187075) (lf 7674611236765148987428) (lf 3187075) (lf 3187075))) (node (node (lf 3691192343) (lf 1008923975214694486) (lf 3691192343) (lf 3691192343)) (node (lf 1116994424628641944) (lf 7084369475098456277038) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1153045214564843680) (lf 12818350128) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309875) (lf 828755793683021866) (lf 3309875) (lf 3309875))) (node (node (lf 121506572230797) (lf 113259361976336) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459221259480481796) (lf 1116994970491748410) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13577312605488242360368) (lf 134155384815684) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3440993) (lf 7453331383668640809016) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 103359999148092) (lf 1138823)) (node (lf 1564833) (lf 864770301614358544) (lf 1564833) (lf 1564833)) (node (lf 15638077577) (lf 963883578277150798) (lf 15638077577) (lf 15638077577)) (node (lf 16309182643) (lf 1099000918584492112) (lf 16309182643) (lf 16309182643))) (node (node (lf 6198790635083801870468) (lf 981891931351760920) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 8043708241229526974488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728595) (lf 1004403881369075724) (lf 1728595) (lf 1728595)) (node (lf 14020102025499227619388) (lf 846753700323491852) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 82209907429036952849055752) (lf 15033983072) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 133603213598867) (lf 1376368) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410684874907) (lf 860280998456541222) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490065) (lf 7674674287159932289060) (lf 3490065) (lf 3490065))) (node (node (lf 84628054252196339615170568) (lf 13087244400) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227823600260169882) (lf 105565599039546) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 1004418177570586674) (lf 7852564517) (lf 7852564517)) (node (lf 3260741) (lf 1044932977064558640) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 1098987168514752580) (lf 4630618117)) (node (lf 6509830173) (lf 1116971880479064080) (lf 6509830173) (lf 6509830173)) (node (lf 120410416439435) (lf 1008926170815397978) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712130775) (lf 630578720528236552) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887580933094851559428) (lf 107212853608476) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1044936279962468488) (lf 963862689703706652) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16443482323) (lf 860278798225293332) (lf 16443482323) (lf 16443482323)) (node (lf 2105567) (lf 7305649324896429572116) (lf 2105567) (lf 2105567))) (node (node (lf 3422773267) (lf 107214598438966) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669491) (lf 963883581229940814) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890977949) (lf 990896932522786854) (lf 123709890977949) (lf 123709890977949)) (node (lf 3359007) (lf 891802892078989348) (lf 3359007) (lf 3359007))) (node (node (lf 1269787) (lf 6715317483540607893520) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 136353267253326) (lf 1581247) (lf 1581247)) (node (lf 9076870068535266164902) (lf 105015977476156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211601) (lf 1098981670956531760) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4765048839) (lf 107213659176976) (lf 1098992666073038928) (lf 4765048839)) (node (lf 15101075617) (lf 1008898685709058072) (lf 15101075617) (lf 15101075617)) (node (lf 44535523139599) (lf 1004384089891045384) (lf 44535523139599) (lf 44535523139599)) (node (lf 70926621024345) (lf 846751501300236296) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10537246853) (lf 119859855032410) (lf 10537246853) (lf 10537246853)) (node (lf 1548459) (lf 10469998620) (lf 1548459) (lf 1548459)) (node (lf 103366625961301253300994070) (lf 1044957719029415956) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8658067521) (lf 891794094777991188) (lf 8658067521) (lf 8658067521))) (node (node (lf 10182728842672787832836) (lf 963883583041880142) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115288719513) (lf 11275305072) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827023) (lf 1004418177033715754) (lf 1827023) (lf 1827023)) (node (lf 3244331) (lf 91264028901414) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 92368641327120) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151776) (lf 8265006136212335362102) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7584211023) (lf 115454224400447) (lf 7584211023) (lf 7584211023)) (node (lf 3293529) (lf 120952453791792) (lf 3293529) (lf 3293529)))) (node (node (node (lf 9739988966106397196292) (lf 107212048302096) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 119856968712216) (lf 1368103) (lf 1368103)) (node (lf 62128917192783) (lf 1004418174752014344) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153058410315186360) (lf 738667310608580620) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 13892706443) (lf 1008913530592428078) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176664260774) (lf 11678318638) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1794139) (lf 891817740586237988) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 846766893926055972) (lf 3293443) (lf 3293443))) (node (node (lf 10268893319) (lf 1117010366271782998) (lf 10268893319) (lf 10268893319)) (node (lf 33539064487979) (lf 8265006131814288850990) (lf 33539064487979) (lf 33539064487979)) (node (lf 827427) (lf 114355585286192) (lf 827427) (lf 827427)) (node (lf 3522871) (lf 93464394334250) (lf 3522871) (lf 3522871))) (node (node (lf 103914386137229) (lf 9664593936) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687948871) (lf 8043744292016778559552) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990771) (lf 122608834773062) (lf 1990771) (lf 1990771)) (node (lf 3539297) (lf 891813885987291192) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 286725) (lf 3309923) (lf 1044936275599589432) (lf 286725)) (node (lf 8117414157133615939732) (lf 819734304535265296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736550504384708614) (lf 9150566950839874437184) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255332435) (lf 1004418179181199434) (lf 8255332435) (lf 8255332435))) (node (node (lf 92919001325703) (lf 92369916723224) (lf 92919001325703) (lf 92919001325703)) (node (lf 10847144912192639614982) (lf 8264961083723387158552) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1513262256791076880) (lf 1004384090159480844) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8389615675) (lf 846753699786522636) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187857) (lf 13087719478) (lf 1187857) (lf 1187857)) (node (lf 62126769446959) (lf 963865989043896366) (lf 62126769446959) (lf 62126769446959)) (node (lf 67626072694859) (lf 1004417077119418404) (lf 67626072694859) (lf 67626072694859)) (node (lf 3178761) (lf 90165859450916) (lf 3178761) (lf 3178761))) (node (node (lf 12282159239) (lf 119857707090010) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 9150548926545760272430) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 120952655151152) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 7305757423382114566186) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3277173) (lf 9002902924058358759484) (lf 1597579)) (node (lf 1826971) (lf 8043744265628499492880) (lf 1826971) (lf 1826971)) (node (lf 15570960520) (lf 9150593980134220103758) (lf 15570960520) (lf 15570960520)) (node (lf 1675407238955417700) (lf 1099000918718709842) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5033517067) (lf 107212585271320) (lf 5033517067) (lf 5033517067)) (node (lf 128104447402149) (lf 8265123213309972791320) (lf 128104447402149) (lf 128104447402149)) (node (lf 12470512451469747699730) (lf 1004411577950584844) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1056891) (lf 891789696731480076) (lf 1056891) (lf 1056891))) (node (node (lf 114909770817673) (lf 16643981379) (lf 114909770817673) (lf 114909770817673)) (node (lf 8929061901273685835922) (lf 1008906383364194358) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 1004400584578973734) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277077) (lf 7305757420083579682852) (lf 3277077) (lf 3277077))) (node (node (lf 101715094462601) (lf 83572547584016) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723839311901) (lf 12483264570) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986798663) (lf 1004406083345154104) (lf 7986798663) (lf 7986798663)) (node (lf 3260743) (lf 936849882931986480) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 1044949469739221060) (lf 10000343173)) (node (lf 6509830161) (lf 7084252369413516525592) (lf 6509830161) (lf 6509830161)) (node (lf 1810635) (lf 123153624727648) (lf 1810635) (lf 1810635)) (node (lf 16577781943) (lf 7674584199774221926408) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321394720907) (lf 1376419) (lf 86321394720907) (lf 86321394720907)) (node (lf 10994736881380117200906) (lf 92369446731804) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14765670548) (lf 860288693830090772) (lf 14765670548) (lf 14765670548)) (node (lf 2023663) (lf 765693306419363860) (lf 2023663) (lf 2023663))) (node (node (lf 10403094675) (lf 1008913531397734458) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 981902377785966678) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 1099000915765919782) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 936838888352776228) (lf 3195173) (lf 3195173))) (node (node (lf 6107389979) (lf 702640714223419408) (lf 6107389979) (lf 6107389979)) (node (lf 35738222010417) (lf 14362312790) (lf 35738222010417) (lf 35738222010417)) (node (lf 1621361843598311524) (lf 122608163684412) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3277139) (lf 5906137136) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355786375) (lf 878301992559493136) (lf 13355786375) (lf 13355786375)) (node (lf 417827) (lf 6715398552731947221016) (lf 417827) (lf 417827)) (node (lf 131405666967751) (lf 122604673695752) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905775554793) (lf 990866690986770440) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5301739535) (lf 136350717468792) (lf 5301739535) (lf 5301739535)) (node (lf 1548429) (lf 864776897878818844) (lf 1548429) (lf 1548429)) (node (lf 999917328870719638) (lf 105014366699556) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8657969217) (lf 6936723459416915230756) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537312403) (lf 113262784806990) (lf 10537312403) (lf 10537312403)) (node (lf 106115288604825) (lf 113261375242286) (lf 106115288604825) (lf 106115288604825)) (node (lf 106390194929471084095537184) (lf 1099000916034355242) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3457327) (lf 6936804525309719674918) (lf 3457327) (lf 3457327))) (node (node (lf 51131384569877) (lf 7084333429808762830864) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 9150593966940080570422) (lf 614467) (lf 614467)) (node (lf 16040714415) (lf 14965997636) (lf 16040714415) (lf 16040714415)) (node (lf 3490139) (lf 7305739413381651562546) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155659) (lf 3260777) (lf 9002947957855609290808) (lf 155659)) (node (lf 270359) (lf 8264979093723850162192) (lf 270359) (lf 270359)) (node (lf 15503909063) (lf 1116998268758130752) (lf 15503909063) (lf 15503909063)) (node (lf 16846332147) (lf 1044957722653294666) (lf 16846332147) (lf 16846332147))) (node (node (lf 92919001325701) (lf 878301993096364056) (lf 92919001325701) (lf 92919001325701)) (node (lf 100616656707719) (lf 7600923333064909127704) (lf 100616656707719) (lf 100616656707719)) (node (lf 15101206735) (lf 1004393985764278284) (lf 15101206735) (lf 15101206735)) (node (lf 16846315739) (lf 990868890009862156) (lf 16846315739) (lf 16846315739))) (node (node (lf 44533509398543) (lf 13087801408) (lf 44533509398543) (lf 44533509398543)) (node (lf 1466419) (lf 95668786921518) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 122606553071652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326217) (lf 6789203550022498926628) (lf 3326217) (lf 3326217))) (node (node (lf 1253401) (lf 1117015860944044067) (lf 1253401) (lf 1253401)) (node (lf 138001394393267) (lf 102266795671606) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990851) (lf 134155384815664) (lf 1990851) (lf 1990851)) (node (lf 3473729) (lf 93464394498090) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1089541) (lf 3375481) (lf 7748569363040101335100) (lf 1089541)) (node (lf 1564815) (lf 963849493416689680) (lf 1564815) (lf 1564815)) (node (lf 12175256455500754599946) (lf 8265123247394833252438) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023543) (lf 1044957723861254236) (lf 2023543) (lf 2023543))) (node (node (lf 13624270987) (lf 13087506460) (lf 13624270987) (lf 13624270987)) (node (lf 101716168319113) (lf 9150593950447406153752) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430134419) (lf 1004423672578670604) (lf 14430134419) (lf 14430134419)) (node (lf 1007679) (lf 990868890010025996) (lf 1007679) (lf 1007679))) (node (node (lf 936836693155233932) (lf 864791194952532022) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 65424633258023) (lf 927843789094633530) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555816989) (lf 105014501081126) (lf 53332555816989) (lf 53332555816989)) (node (lf 3424537) (lf 891802890871013412) (lf 3424537) (lf 3424537))) (node (node (lf 101715631349897) (lf 7895891089861657165840) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559197) (lf 123158187999296) (lf 12953559197) (lf 12953559197)) (node (lf 15638257863) (lf 1004413779926663224) (lf 15638257863) (lf 15638257863)) (node (lf 3195211) (lf 1098979471933243440) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 120952453791812) (lf 11074183301)) (node (lf 12953329821) (lf 783718704340123672) (lf 12953329821) (lf 12953329821)) (node (lf 14832771213) (lf 12818571332) (lf 14832771213) (lf 14832771213)) (node (lf 66528440393833) (lf 846751500763267080) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537246859) (lf 102265857007674) (lf 10537246859) (lf 10537246859)) (node (lf 12550758539) (lf 102265050841116) (lf 12550758539) (lf 12550758539)) (node (lf 1761367) (lf 122605479165972) (lf 1761367) (lf 1761367)) (node (lf 1958079) (lf 81369766428692) (lf 1958079) (lf 1958079))) (node (node (lf 14161207443) (lf 963875884313002048) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 117659019477078) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 1004403883382341674) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 945846087607533604) (lf 3326245) (lf 3326245))) (node (node (lf 14698127515) (lf 11275468816) (lf 14698127515) (lf 14698127515)) (node (lf 106115557171361) (lf 15033303136) (lf 106115557171361) (lf 106115557171361)) (node (lf 136355080093864) (lf 108864469516356) (lf 136355080093864) (lf 136355080093864)) (node (lf 3473751) (lf 108857557303344) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13355901063) (lf 927831143100301328) (lf 13355901063) (lf 13355901063)) (node (lf 1466531) (lf 783709905562746904) (lf 1466531) (lf 1466531)) (node (lf 131405532684431) (lf 860290892048072712) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303956283577) (lf 666609715228344332) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5301723143) (lf 11677319203) (lf 5301723143) (lf 5301723143)) (node (lf 61026049810471) (lf 9150512887853136592924) (lf 61026049810471) (lf 61026049810471)) (node (lf 66526963769431) (lf 1004400584444756004) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248821441) (lf 765702099828031524) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537312389) (lf 113262784905294) (lf 10537312389) (lf 10537312389)) (node (lf 864792845495894168) (lf 136351119769646) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1013431976714698912) (lf 105015977410608) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195187) (lf 91265371242534) (lf 3195187) (lf 3195187))) (node (node (lf 86322065875085) (lf 100065222246416) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 864793390553235514) (lf 1728707) (lf 1728707)) (node (lf 62129454063665) (lf 127558314950724) (lf 62129454063665) (lf 62129454063665)) (node (lf 3318163) (lf 8560181060790966075442) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 891816085010546748) (lf 1204357)) (node (lf 1319067) (lf 8265006115321614434320) (lf 1319067) (lf 1319067)) (node (lf 15638077639) (lf 8265105228598277226574) (lf 15638077639) (lf 15638077639)) (node (lf 16577880243) (lf 122609505861712) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268844169) (lf 927848735823216664) (lf 10268844169) (lf 10268844169)) (node (lf 127005338427527) (lf 9150449835259330035736) (lf 127005338427527) (lf 127005338427527)) (node (lf 1712273) (lf 122604942131212) (lf 1712273) (lf 1712273)) (node (lf 68727732084797) (lf 828739301813977100) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 44533509398537) (lf 14631067738) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816619585683) (lf 13825802318) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439131) (lf 1098983323445657636) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293453) (lf 801730899531415588) (lf 3293453) (lf 3293453))) (node (node (lf 48932092846089) (lf 123158389555296) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227824150620029098) (lf 12214730806) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 1004411580500721714) (lf 7047258181) (lf 7047258181)) (node (lf 3178821) (lf 891810587452260400) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 936857579513495620) (lf 4630585349)) (node (lf 2214830105) (lf 1008885488885170192) (lf 2214830105) (lf 2214830105)) (node (lf 14698537163) (lf 1008923971792142422) (lf 14698537163) (lf 14698537163)) (node (lf 113038991888536552793096246) (lf 630578717843881992) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 7453250302387237781643) (lf 963877533110681628) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 828755251310133384) (lf 11275567132) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 133605092909203) (lf 1099000914021089292) (lf 133605092909203) (lf 133605092909203)) (node (lf 2105595) (lf 8560280119092047478796) (lf 2105595) (lf 2105595))) (node (node (lf 3422724115) (lf 1008906383028650038) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 105564391473216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567320846287716380) (lf 1004417077253636134) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3391773) (lf 7453376408669798318116) (lf 3391773) (lf 3391773))) (node (node (lf 828746454143238280) (lf 756690508969115664) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516155) (lf 117661569302606) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 122607895248952) (lf 16577781959) (lf 16577781959)) (node (lf 3359055) (lf 103359999082544) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764803079) (lf 734172510832263184) (lf 1044946171204403274) (lf 4764803079)) (node (lf 15100813465) (lf 927833892416241688) (lf 15100813465) (lf 15100813465)) (node (lf 1695823) (lf 860264503768612872) (lf 1695823) (lf 1695823)) (node (lf 66528306077785) (lf 1098953083654111240) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537279629) (lf 117659019796566) (lf 10537279629) (lf 10537279629)) (node (lf 11476967565) (lf 123155772080156) (lf 11476967565) (lf 11476967565)) (node (lf 65426915254343) (lf 1004418175557320724) (lf 65426915254343) (lf 65426915254343)) (node (lf 8658067577) (lf 7305712375291212873748) (lf 8658067577) (lf 8658067577))) (node (node (lf 7748434236364146507923) (lf 1116998271643877440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 1117015864165466208) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843423) (lf 122606955561002) (lf 1843423) (lf 1843423)) (node (lf 3326247) (lf 1098968476817227812) (lf 3326247) (lf 3326247))) (node (node (lf 14698111115) (lf 927833891879370768) (lf 14698111115) (lf 14698111115)) (node (lf 869299194305118368) (lf 1015920) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1957999) (lf 122609103093828) (lf 1957999) (lf 1957999)) (node (lf 3211609) (lf 990906273405468720) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13745036271623) (lf 1008895936393117712) (lf 13745036271623) (lf 13745036271623)) (node (lf 1315106069256880132) (lf 105563317338136) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092566125265038) (lf 891817738707189768) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445854497302812360888) (lf 7305649320498383061004) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11745239183) (lf 878307492130979886) (lf 11745239183) (lf 11745239183)) (node (lf 131403384971431) (lf 9150593952646429409308) (lf 131403384971431) (lf 131403384971431)) (node (lf 1549304248956297302) (lf 1004406082002976804) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3219847) (lf 765702102512386084) (lf 3219847) (lf 3219847))) (node (node (lf 5838675991) (lf 1008923977362178134) (lf 5838675991) (lf 5838675991)) (node (lf 9150449853405433495704) (lf 819750797209681966) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 843877) (lf 6375899184) (lf 843877) (lf 843877)) (node (lf 3359031) (lf 846770192460939306) (lf 3359031) (lf 3359031))) (node (node (lf 88521223348365) (lf 117657408552976) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459221259480481796) (lf 7896134310629814681664) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13577380161132323012656) (lf 1004413780866187334) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3473761) (lf 7748479288848530505784) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 990895278289092668) (lf 1204359)) (node (lf 1826977) (lf 7896134284241535614992) (lf 1826977) (lf 1826977)) (node (lf 15570960582) (lf 8265123242996786741326) (lf 15570960582) (lf 15570960582)) (node (lf 9224480056519836713138) (lf 122609640079442) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1138699) (lf 1008913529116033048) (lf 1138699) (lf 1138699)) (node (lf 8486322021408760414342) (lf 8265069170114444247064) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 63228026216531) (lf 860290892316508172) (lf 63228026216531) (lf 63228026216531)) (node (lf 114852675792889672658288700) (lf 7305757406889440149516) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 79724190736521) (lf 1335408) (lf 79724190736521) (lf 79724190736521)) (node (lf 837769598262853778) (lf 16644374648) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003407855771) (lf 1004396186532397094) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522833) (lf 7748461263454904713252) (lf 3522833) (lf 3522833))) (node (node (lf 84628054252200188107210760) (lf 136352529088632) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 117660227125306) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 122607492595762) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 846777889042399280) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 945866977925742660) (lf 2483200005)) (node (lf 2214797329) (lf 79173159616528) (lf 2214797329) (lf 2214797329)) (node (lf 981897982089117834) (lf 9150593986731289870426) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130743) (lf 8117197971152999383048) (lf 16712130743) (lf 16712130743))) (node (node (lf 1206973497100812292) (lf 1116999920441557020) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1044936279962452104) (lf 981877088213221404) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14832787605) (lf 1004393986301149204) (lf 14832787605) (lf 14832787605)) (node (lf 2105535) (lf 7674584206371291693076) (lf 2105535) (lf 2105535))) (node (node (lf 5570256915) (lf 1116992774085738550) (lf 5570256915) (lf 5570256915)) (node (lf 101717107859607) (lf 1008919577503727694) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810651) (lf 1004423674323501094) (lf 1810651) (lf 1810651)) (node (lf 3408159) (lf 9002902910864219226148) (lf 3408159) (lf 3408159))) (node (node (lf 1946378251) (lf 6862891436130552741904) (lf 1946378251) (lf 1946378251)) (node (lf 1564859) (lf 119861129461846) (lf 1564859) (lf 1564859)) (node (lf 1908841) (lf 122608163520572) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 108856349327408) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79187223900077411688054791) (lf 878297594512916496) (lf 9003056057440805912656) (lf 79187223900077411688054791)) (node (lf 8265006124671490523280) (lf 92369178198040) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 61028197556295) (lf 860277697908342792) (lf 61028197556295) (lf 61028197556295)) (node (lf 66527500640313) (lf 7674692286165279014920) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1155205) (lf 123156577935456) (lf 1155205) (lf 1155205)) (node (lf 1400973) (lf 7084369465202851627036) (lf 1400973) (lf 1400973)) (node (lf 103367511432038939215151126) (lf 860278799299035172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8658034801) (lf 936830091722784788) (lf 8658034801) (lf 8658034801))) (node (node (lf 1243006692703223812) (lf 981897979403911246) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 136902151184567) (lf 136350717149304) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 122606955724842) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 936839987327270950) (lf 3260715) (lf 3260715))) (node (node (lf 33537051025421) (lf 1116985076229275664) (lf 33537051025421) (lf 33537051025421)) (node (lf 1153027620231119008) (lf 864791191529979958) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584210991) (lf 115461539381316) (lf 7584210991) (lf 7584210991)) (node (lf 3342681) (lf 127550328864816) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1188959098322862084) (lf 1116999919636250640) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 30239724199943) (lf 123155503644696) (lf 30239724199943) (lf 30239724199943)) (node (lf 53331750412305) (lf 122604674023432) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153058410180968632) (lf 8117306059743079727116) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 11745222791) (lf 95668451278894) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664260750) (lf 819750800967778350) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398278219) (lf 1004411579561197604) (lf 51133398278219) (lf 51133398278219)) (node (lf 3318163) (lf 90164517273636) (lf 3318163) (lf 3318163))) (node (node (lf 12282175639) (lf 1117010368419266646) (lf 12282175639) (lf 12282175639)) (node (lf 32439015923739) (lf 9150449847353957941294) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 122609505796144) (lf 876647) (lf 876647)) (node (lf 3277113) (lf 6936777505910978658346) (lf 3277113) (lf 3277113))) (node (node (lf 121506572181645) (lf 136349106503696) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834057990151) (lf 8265105220901695832128) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255348851) (lf 1004423676470984774) (lf 8255348851) (lf 8255348851)) (node (lf 3162467) (lf 936849882932084792) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p32075 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe5e1df8396872b0efc1ca429f84d60a7a14dc26b05350a8613582a0863f09bc18f432384de0c8a25dc3ef09750a66135829889db156c27644eb8ab613aa274c55b09d10d161e0834486930f041a4507181f641c2193c26f064d0c861378320864b09bc19242d384da0b4a20ac3eb082913962ad84e489cf156c27343d9877a0f621edc3bd07b50f5e1de83d68ae3155c2b845298ab214a2292c5590a49148e2ac85228a4f1564293456f8aae15ba2b6c5570ad915ce2ab8572a2d30fac8b4516386ca458a857c55b215d434613790d0a1730f0485c514b8aae15148a551918336463e3fa872f90661cba17fc299053e16d417f518da0ee0a7c2d88424a31705ac0d95189892e04b28c3c2fb01fe03dc04e473f8e7e08528c2c04107f1460e0b0911307f1460609c83f6a2ff173c8bec5890c591f463fd87d08ef320cc3bc517b8d262f3284cd099062545e61658394a2ef073410151758c4a0fe48b9c79f105145c609b83f6a2df093c1ee516d84aa0f728b5c257037119fe032867ea2d301c42dd8414a2cf03fc07d802ca2cb162c010829ca2c70f0431f817f069145862a786e90acd3b467688fb903c63a3a47bc1d511ed457e0c091509d8b08f43fe81eb0e771e5439d456b8a9e15aa741cec51ed6078c741515d878205fc1a24b238fea20c6419883094a72c8c52a835314a52c8e1ab83551645456e2d885cea2b30194023809ca2af04cc3cb43f787c601040af911307ed2cae5958a60a2ab0fbc26451538396033410151518ab6191420784ea87330efc1cc514f842e08840d8514d8092019404e514b84ae15c23b1c7870ec52cae59c83511655452600d80210139451e2dc9142a28b007c04e514380ca0a7a2dcc5b90b6a1b4a8a0c2cb072d0c4e1338312a27f092c0d84b7f86122dfa386c7ef0e19424613585b105351d968488764a27b0394179439b877e0e6a89dc1cd04110c061e18300a2730ef412783d6a26f165c2e342c384ca0284161513585fa44ce2f28592a263134427d512f84ca0284163512d884e10942338414a257109c837842487bf1bbc1ef51298b2e0fda71cce391c9a044c7424e39822a045c71c4b919d9239340c98fa894ef29dc8948b9106ae2e62894c35106aa2eca53bca8314e60d4c53b5127809e05c2892c6c10d6e19f2891c6d90d3d44860c084e8a23f0efc3078613073942261f385d52112446288ec217044206ca88dc3bf0c1e184c1cb511984ca029c16351178c22131a3cfc7ef0f3d445610b822103711ca63f78728a16b0f8c0f290b5219e444e3d0872b8f0e1caa888c5890d2941de2dd9076a21f0ef4377825d07b5443637784990ae5442e24186e52213177c3fb9107903a206c2fb51058dde09741ee51038bbe0eec18480e505e1440607b812ea1ff1b741e450fd8a9e1b942418568a1f709641ee50f987d615742ad84148aeb1bbc2ba50f78cd619cc369476d814e0b12099c8390ed904b6099821b025943d6134804f04f515d62ab825d0ae906ee07c812a836f06dc10c81baa1e7055425d433587720cd2878c7090f3143661da90d887eb00dc1fa50ef87d601ac0818414a1db0ce483b50eb805a41ec18d8348a1d321243b250e78fe61cde4208736853b09ac14e507784d641da872c3bd0dda0d7c1ef50e3877a0f7a870c1c30a21425e2ae8103212d11d61f5830108ea01c420a50df8d1e12c429250dd8a9e092486c856921b71e443fcc7fb0ff1436612483cca1af05fc12a835d0371435613d804f0999434e2e48674a1a318740aa8322841b03dc12c81288417082c10b820ca19f04dc0b050cd8b52017420350cb816216342c582d303a200b2864c90100fe431e3a3870990761c22862c49b214119fe03884248cf719fc35c867aa187110c21350c18f96212439650bf8dea1e5a37fc3f10f3e1bfc85ec74d12010fc61f183f087f30f8c1fc50b7849606d23acd0b70eb142ee3cb83f8a17319240c583488f5b1eb485bc8390f2d09de01e82650b3e09da0d1c1a9034608ca85ac59b00820fe2859c61b0d260c92858c13902c142be324818b09d142b611e82150ace1cf442487f0a1570584854c74b0e4f205439350a782ee18c40cf8665214b1ccc3fd8834a147086c10c83010d8e0d2a850c5570ae9427e84d8233034a05c284ec5930bd2183c369509b828e051411950998eda20e441150978bce11d284ac3c305fd41b6137906c8eaf157423a47038e061d5a3d4c7ef0f51424e35a85f9108e424642488168f4720e43d646f58dea1e8a847c8390eb11f1e3d287ae8df71bec3e3508d80120004845c5a3080920362e386f78dee20323b9c6fb0ee51e9637b87a48ea71d4c41d876ea11310c4843c7b30ec1421641d875285f70f0c17d47b38dfe1eca841c75310761d6a3a8c8390ea11dc63b8875d90561d72840c5a50b8d047608e907f8fee1c6e40e871aa0fb06140c4802ca0f7061c0c1802ca0f305f40bd802c87bb0ef41ee507780e20a7a83ac781109220f21e5c3b5079541ce0a48322a0e31afc35d82cd05fd41be2468414a0db05243098322a0d708641108208a0cf05fc0dc49558436088c104490184c209da47bc6bf0d6e0b3c1cd486d92022554436830911ed24068338901060a21f2834c149005a163c1925067860e0c2c42f506580d201b411949eb860e0c2c4f543f387c60fca831c2490791) (ReplayFast.packedGroup 6 0x1e440e790df0ff215ac07091df150613c45e284ab246718b42625231977a17742fb522f875e46ba916c56b231e067a915c0dd02de0812902c6e5240948a603a827d0575489e2cf922580861bfa911c74f0f41488683d834aa43f03c4232521d8d2614a290dc25506ce438a069c0d3019200b28d7d1af17a947f631a91d582f213828d1c6870a661b6c8d151af95b62f648ea8bd10a6608f458f839f235e2ecc1d8921713fe03648fe839f1766485c4ff86db163e15a48e387fd060e1e4c5b7883b059603dc17d828914ee025604a921984a604a290bc4830616471a8d7c5330db608f458f921713fe03648fe91af0ad1485e1d48ba50d0e14cc36d839f240b468c87e520182fe0d228eacbd517b2480456d839f242a2ecc1d8921713fe0c2c8ea87910f76151424a8fd70a622f3434981d9240a149c5de8429238717748e152178db2096c24c80d9025e03dc9048b6ea42b12542ba52138796473c08c52118d22074418e839ca413177c1839208a41f03dc906c2cb2129482e868839ca413475441085f6a4032f5490089ff09022ef45ec86d915b611ec1cf92030d6e1bbc5d983b1061647543c588090a8a48145e68531240f1a143505205886e076429352038a8a15b2900cb1f23ff03648fe473b8e7621128fec47b23f7026409651f98a9613128fbc1c70a214386214843721c22f328fac21b045206ca8f9c17f069547c6032829ca3df04bc2258756a3db0a741a651eba34615a28f4c5b10539466e128919aa3cf073c29351e58bba118a8f1c25b0add47860e185310d0a14428e4c23d2391477e125816b0409477621c80b6a3b710dc84b51d983b21a4c29351d7881211dc354c6c709d517ee06c812e8beb17ec35485f4a3ab08ec8e9c6e70795474624b812ea39f1c743c851cd81ee42528e5c6e90795472687e90e703d9471e37483cb238b436c2b451c381ce118a8e0d1b90bf146fe40a85f8a2e745cc1f8519da33a0462410c793104146f602e86f30f2d46ee024827aa37346d42b551b78ad246d63fc881ea367179c84a51b18bc20bca8d7c7f310120e7c1d48ba5235b1a1c350471f82361c7c2fc51ab8df61e728d4c6850a1d469e0738700a34b08a40dc51a38d42468640487f2a33f43f483f811a87bf0ef41ef519d81ce2ef28cdc5490ae51cf63b1873ca33305940da5197839e2f328cac7010fe146360308063046545e60b3802c823b120c08e90fca28f08544015141823217dc38fc71f104144f600e809ca26b166c8ba51298a561332886c24b231543fe067802ca1d7102427550e18d0a20ca86eceff0b363c3286ac5330acd434e24a90a0a1931e143fe50bb82aa18741924475878611d285ac59b217542b61e090eaa14f153c85642ff84d60bfa851c26b2319422e1e19134a11309ac8a3506f806a4322834c26921a9418e27990a696570ed486e4a5384de41a2427c3bf22f1213601b91289097029c8444849877644f2423c3c3228121065298b2a907f155c886483b876a43fa1fac3e307e920e602090b48edb17543b648338aa24382416c21d214520ae1f2908a904f1674480481d8082433a40dc63b21a51fee2cc890084e7098413943cd876a0f32178c3bb05e10b1e13282c68593099416442c584ca0b1221ac3e7086915a62a7856888030f94200440787ca101a19bc3b9066d0a1e13182868507098c141428584c60a12140c26305010bce1dd82f288630f9c218427584c209d218ac26706291fbe1da906287930ed41e447e787d641ba3cac04107e5129e1f484a688070f94201440587ca1012251c3e9094512961f484a48a1b154428645118aa21442231c55508c51c163ca87048f271e543c947858f2a1e123bec7950ef91da63ca87688e3f1e5438f42158ff6085202fc7fb00bd1ce63fd87388f771fec3dd47878ff61f9a38ec7fb0e391cce3fd873280231e1c008474f8f0e1d3a38cc7870e311c3e3c3870e8dfb1fbc37e47dd8fde1f7238bc7ef0e2d205640e881a8f7320743dc4767903a1d9a3e6c8330f99050e42081429013210441f47e390821f8a400c84910011c0642487008fc321243f047cb90921f2a3dbc8490f6d1e0642487808eef21243bb4637902a18da403c815104d1fae40a87ea8fb720543ed477f902a1dfa3dfc82b0f7d1dae415876a8faf20ec3eb47bd90761ef23a0c8390e811bce41c86f28f8720e43e146b590961ad2402c84f0d69200e42686b49003211c35a4637905a18da2c3c8050b0d1ffe40185868e8720042c347418ffe161a39ec8090b0d1c864038586842b1d0410a47058e860852380c73d0429050e390814280bf1c1402f40118e02004237ec6fd00211be637c80108de71bcc0084389876e0e221c2c3b707090e1e1db83868a1f154428744df8aa6137a26ec55309b913862a984e088cb1554232442f87ce10ba219c3e7086512a61f484a88acf153c2b345638a9e158a2b2c54f0ac945861249160a29b0a948a643df84ba0f7a8a1c26b228544862ad9120a1db16ec87650fd848e43f286cc6e921b144662ea9118a327096488050f38c3a43ca859c26f216543361f290cca1bf156486f42fd87860bf2181c3c3060509ee134827a88f3157423c45218ab2148221fc3ed087d41ce137907288e7157423944718aba11c223bc55d08ed0d1e1e0834686970f041a5434d87820d321cec3bf0739)) (q (ReplayFast.packedGroup 6 0x2e6608191b2963f02fc4ffc7190f4124a63d083f8924b171c427c6f70f3106ee03a827d0b7e0af2085cb1f037627fc8ff810a83772f540dd830b17322eca0ddcbd5221227fc5e88bbd109e0934870810b08f646bc494892501ae06ec1058209008e02149334bd1909e0934870810b08f611f42b78bd0a2134384427810b08f6120c9178bd0a1c3152c4274bc5877e2f127dcc047231a00b25ecc1ad008e2e968c6809c95b746842b3484f95b62f44085847b174a478c4274adb95b62f6272fc49d098d2b6e72f8bb3174a2b6c8d78fb8979b1cbc3c683cc974b2b6c72f8bb304762f6492a878b10121e4439c87870dba0e9c295853f179a070c34281eb0d3e143c0ac862116df1274264484f97b227fc5ea884f22122f4456d8e5f176608ec92a87910e721e1c085847b09022ef45b780b9174a14c45e6902d886e15bc2b682170d6e149a5d2c3a7047643840f69257038648ec8bd8ba496df042c2408bbd109e2b6c23d8b6f0a622f3421b845496df042c2408bbd109e2b6c72f8bb3047649543c490e90f221e1c36e83a708f646bc8709097205a2dbc88192430d0e212a427c84f2213042c2418bd49f6b1e1c0e18685042a13542874e5fa35e497c085847b1cbe2f5412c847d177a03e42fd4e5f93fe2f545ccc10b08f6120c2ba8bd0950709248e34389859e49aa085c10b01b2042c1c4812d01322c7a427c54517a11c6e3f187f28bb3488c1fc41998bba039c8a0410b82162ecc4ff8199109e03845d985d917a209441c491af1f6a2f641d18ba50a9244ea2ecc389235e3ed45d98929124a1c6c5b785d9174a0e8c5ec471b87123a2c930925d17a906660858bb313fe213c56d810b17660e248d78fb5074e2f62085c9ff0e3646bc1278bd522720d3c8828bd124c2397c58f835b06ce2e6454183b902ea03845ec854f235e465c87e87f50fe21cbc08583890a963ad2085c10b02221c040cc81bd02b2080a72fd1af049e44145e880e117b2465c1c4854b1fad1c6e38d8bd490670ac487a471b93fe2b6c38d8e5f017246bc8828bd1233a46bc8848b6f1d422e948828bd1246220ca750d24f05960f7410b821b249520ce8d791c9106606f40e181c124a62f3272fd1af22122dbc58f8ea1174a48c472f4ea1a49e3a8410d83dca4630e945ec4ea1a49e0b2c1ec82e905460bea72fd1af220a2f4458f910916de0e2475081111cbe20cc1749269055e086c1eb483385962e949248bd88e372b6c8848b6f235e44145e8883322122dbc8d7910517a21c6c8cec53317b11c6e05c9261071243f47eb87f708921c6c84b919c906746bc1c48fb50dca2b6c74581e921fa1fc43fb87e1102a48c484b85e7020610a421b920d179a2e943468832a21346bc8828bd10dca49841c48309221202e492c510986123ed43728e8b221207a487e526d8f961fc42b5526b862e00b2929d253174949a617d82a505d10e1e0e08386a4cf07240e5802c8713125c1c44387874a0e1a91dc1bd038648ea7dcc533074e3ee2932c1cf0411491640b85f6a31f15ac8c781a0871327fc8d78389248a44145d9884f86162f522ecc5d90436213a922cbd1071227fc9309245235e2f54185830917662c7c5b7824f22720f741ad836717b2493c5cc8a83174a0ee40ba854f235e03842469197177a43f407387f10e0206f40e382090a862f32427c1cd109e0b2c2ec820302920ba40279166871312541c45263854e43d292dc6410da549362f08462978b1a441cc86178c2e1b4a178c5e105e11a6e127913a87132f641c48bd117aa1b944ff926124b64914070869b1766093c8cb854b1d1d249e2e389238dee1d1a1c4c0b917a22f5437289ff24c2496c922838917661a6c5ec47218d760c0234dd1af089a25542ec8ba50746471c8e58bc50f22176e3fc856a8bb30734926438981722f5437289ff24c2496c92291af124e248c12783dd17b21aec9279197174a43f434387f10fe61fdc3c087e1101220542a5820912aa06f40e79095179a0b0428785110712182c05185f70d3617d42ec85dd0bb6165421887b30e4149868d78245048e2ecc92fd10517a1496e5b7849517aa27fc9228bd101c2496a92ec0b924b71b9488490fd0ad62f645e2d1af0a5641ac8cb852d042e092c5e68a8309e22f1425585250d8213a28cbd1af0a5614b48cb8208a4b303942ef9140a4af07041d081eca4ab0e9c36e83caa3470e948d152538d260e6a928c5330db615a2922cadb248a2c7a927c2cb0d6e1aec1cd82232419491624a8bd113fe49145d98bd904720e9c299921717a949165ec92450436085c11c85330db615a45ea91af089a493c1d28ba5221649345b7510b8612442a927c533235e3ee41848b6f24922e94926c2cb24974834361839aa49314cc3439204a48f07041c3c687070d49162a78239235e0f741eb86b706ce0d6c5ea8bd915062e6429983b902ea43f43f887b7091a2ef42ee80e70e02118c0de81c3038210a45e68ba50a5243441cc524387964906350923f90121e2a91ec16902c600b291dc527179948e6377921aa46f152412891fb8dde15c28d7d1fb092a46bc91ac549245f09442b751fb97aa2f448fd91af163e11ec241847d13fe2ef412680d7013206ea8fdd22f235e035c58f849723f546e68dc85f6a45f2f645ea8bd10dca46bc1cf89ff048e48bc5d99217061614ac29691d3179a) (ReplayFast.packedGroup 6 0x374a990cce70222322298fc03707f243c403f4cc785a60ba2635c3c10786424415582ad18d60a9c67880430b3e16c41508053198e42f43868081032636d239ec5d50e7a446298ec0370f421e6438786f701020d5489b531b8e1e0202568cad110214c6698b8d2d08494c5e15292bea62b4c542cc859719f14c566f6859f1a2542960bb8663214a066a3b2c30924e61d944244d0d9a5a33f496b865f1a194c4e3ce860325994b2e9658b10a60f010c9838900a623015c040530f8cb2042a986c03f03224ab296ec18f25b94c2e4ff8d2ea6130aa495f53078e8e1bdc96b530580ae4c0e0c88080a6030efc1e083c306420c7c2c4801f054134761df83c11be234746c940a981520b4a97fc0a1017d31de69683c1078616842d182a100ca31da97ec74f12014bee1df83c325f302d416952f7806a1fea3a1c7430b8d4bd62ea8430a5e70a8c87a52f1806a00cc65c45db8bb61dea977c4f5185d4b1e2ca92c6a5db1bec3d352eb8b324ba649387fa947313cc27a8a28945b28b44da84f114714b9e1e083bd06dd4b962aa80f104294b8e4d4835313554b7e09b92dea58f180c65e4d418dfa1d32696c3c1078634a62dd8071054134960cb80809a43029c2ea843299bf028c0614cbd8cae1892193c3bf0782055430e832698c7303c1aa8bde8107020c6314c8d97620c145b64c6398c6337c1718c6319be0b946468cbd077e087411283bd1a5a080c0f18ace9a3b184c1904ba787422e9a041c3c1077e497c6928c6319be020c117821d07860ef46a08d1d05c60b946968d2106fa2e745b183c7060a34a44f882af0251350663182d919bd34be05080c298c734bc96380831a820ad463180350b3e1bfa6a0cd410b3234bc56ec0430bb21fea568c79f07f12b3e5688acf07462b72970c65702154b7e0af90a90ff54b763268372a5b700fc96852d78b4644da963d2d7258d4b6632d810aa5af020c115821d013606e296ac60b0282129a969c16b07614b1e694808307820ef453b85cd258d4b2653f8a7d94fa14b454252c784e20ae404152c1900e1d2a6a2c3bf07820c7c69ec01704f5020e04183c11621020e96392c919be34f404185990b3a4b02041c3c1077a34f41b78083035a32f46a292c919be00fc0c792d182be1c9c3a589009a8b0efc1e08135026e0c7c692408387820efc10e83bd1a7a0dbc11581b324be34949638c63010635043388d450c064b2466f859d006a1934967c9010e964b36403862481074b2466f803507820ef469e836f031e0f0c3fd8b1515fa1d343868083060a348269ed2c70d7e1b2c33c8d29259a0ef496592c704561afc10e86cb0cfa06e469e8b1b083a428269ec16b09862adc59085331a794b361de8d29259608ac10e81b4a59729441a88b14a59343d496483c1077a0dbc115821d237606ca964d0f5197a08ac10e8d2904f6012463181b103222942963c3c1077a042c1b88d29258b0d4c58a52c38d7e1b2c33a52c19a8219c46a252bf87820f0c95ec065053149ce2ef927289bf13cc26f52bb876e1a1c40052618436088c93052138dce09141859212a57309b413582fc8c3712dc27646178c36185a8bdc02d22ce45ea95bc03f04e54ad635c84eaa567086c3ab524d81e24932958c25507ad4abe01a859d255b02048638900a557015401b8081255343c41f952a78c6205dc370824303361cb439787330f961fd441a84e10ad619941fd847b0b7e108a952c1d90d261492929c6db24a54a7e375867881eb03cc07a802c8a8f151c375929ea39f473c1e6438583821a1c1c2457384ba15ca951c64706994a8636d852d0ad14a7e1288570a18b096c862529b86d24a6a94ec53303d9137e0bb863109bd42d63a090b4a5371bb4871528d86aa4a3294cc1bd0a4d0cde1aa81750c660cda94bc5dd10014a560c584eca45b090c91652938a5a2932948c68523d54a3e121819e8cc718c4331528d82ea4a2a0e4c1c90405053e0a9814f04654a2e370824309ea48b28bcc54b2456082410380cf22f1462e1df81cd046528d6611847f146905f6125817d231530ae2a5922b24d600b2511ca23188a28f423f8c2a9447288c2418481184d288e51c847d14454a262f3810308ed477607e91dca50f033c21c8454924b24941fc51cb8492472a8fbc68d23ed4a1612291030dce43a43c483cca48b2004922507fa0fe04620ccc6e5048e0662941c1790c6a08543bd8334a50303fc1498300a4ff05940b6802ca4fb12ac274527b85be0e6a93cc055050d49de25984c6a463179c918527585f608a41a65273861217da8ced19d03d542ce19290b30c3a14923dcc7b90fed49c607083ad227549be24a856ea4d707240b38204a4c30384101525f82920c7a92ec18b09d5495e0c084eaa4a7159c8d0869ea3d71b6c8f5524ba2ce0c0291dc3ef07da148a918c103060143fe070820a82fb152c110817d02f6477c91590fea4470ebc1ee51c78fe215a28ccc495238d023e21d81d70a4d021e04381b9036e05b483c4087810e023c83c9199005947fe00f8170a38f15142b746ef886e471a2b9c6ef0ae5471e35b86bb0a4e088c3ab51b386b6438c750c6b90d763a828d7c73b03d9467639c8782a32f165c1fc517b859a42528a0c18121d5442611185268e871bdc3a150e185120bf417d86c717a93a86144830117ab08a41a54bd18e521d825d9c3a91d41))) (q (q (ReplayFast.packedGroup 6 0x4c961f790f2a6430ca41894cb18b8a32c403f53199202322a98bcca722d2323a840c5970ab6157496b8ca722d2420464753158db61a92984c69303b20e6a545c3a7074a2a2a921c6dd0d0a490a304c6090d0e0c52981c25506d6438a949c26b04d20ae2524ca492526292a980c59721194bc651c8a2ca55b01741424de38b62378a954c115017d4a562c184a8a4bf129c0068406a357195c27b50b183c642c2855d0ab120137c605180be9bd3169402a8284905712a4976882a9bc70ce414f4ddf8b4a49e26a2c72b02bd347632492949a27105403384269a1300ec01a8e3a98af0b3c0ea83948ea746ac1fc4109874a189a052c0a5244e02941938ca105ce364c0418ccd02120cac6d492b71b7a364c6668137007e0f041de87450e9a1d2c3a387c30e52201c37b816102be079c0c78de925ce1d4c6f883730b3a180c9924753826e020c25e8ddf1bc6182c253819309e631cc15a9315210237b2084c137007e1d4c6f881091b7a09cc09b87450e9a04cc394831302c2182c0f38ddf097a37a2084c03f026e020c08482828ea716743018901062604cc3a2428398ae1d14480857b0aee0c4c3a9828298af1d440998c5682130b6c0844add8b3e2b7267ac14119e934162cf8043120133d630584a899db4b944014ce383260202658c309050932562cf8c8980860fe241bc793106d02a667e9136814b0efc0528cf5064e33b464480a919c60df404183c3192a2d8a64dc5cd0ce902961738c8880b3098c0528059002132461fc90f10101315e141858106250c9e1938c5719120efc1e0831f00460b9c1df83c305a6338c0418cf5192232561768ce699230efc1e183bd16c62d941d18b7098af34141f1808305b20b946488d091936351415782b118ae32c464a8055109a169417687971a1b1d441424d0985c60b64648808307860ef464f8c9505da0f1c5b24d0585ca3282193c30f064e167c2ce8d1c864f48941934cb980aa4ab2193cc771942333419380a91aa90c9e0418d75007e0c9c6ef89010e96201c3a687290e8a1f0c847813904c60bb43b68dd3197218048588627095214c42248de899730c3c68e4c77877e0f0492f4c5b80aa0202627c6590c491f4e3d085d98e9e1fea084cd5505da35d2054c3bf078602a2041c083260204221d9c0a309fe10ca084c1091972316c2cc83b30dfe364a1d9c1091972010c6c9413d8b46344a084c5d91a1232e462d859904c2020c69683b318ee01d448087450e9a1d1c37a870d0f3e1bdc6828c4f1b9e328468683e50b464c44991840700fe171c11f81770de6042409e81410e0a1f4c26f4c779a1232e462d85991202342465c8c5b0b321d343cf83f90e8e1bdc0418c5b18ee32e42cc8c73261236a46f1908d8cbe171a2eccd091972316c2cc80831a5a17646e785a31aea24043a386f708a23764689c5ef0b8917666848cb918b616644808cb918b616642ec4d099972316c2cc8d090f561d3c13a4d098106316c65c803518ee00ec02180011a5a373c650844b08a2374c6ec8459080934060ca815e98b7340465c8c5b008637b2680cc5b197209cc3a6879f1a02316c65c82712629341665c803507f134061fc8dec99fb20443cf83f0997332e462d80831a5a34246898cfd0b464aa467c844b08a2165c6808d0508b2339c84685ef0dea202c2e252a999723424644803d19f1342604193171a12345e68b80370062328268bcc73007a315a684c083262e316c6968451084532e66848cb89a1b31cc02b8dce997332e467c4cf18f8e10c265ccc5b010632e498b93151a260fe43cc86f7262e4c246868cf09973342465c4a6986120c2c5344d098106316c98c4cb998b6020c696931519fa339c62f80572641316e04183c10786424415385b1055a0aac15080531a2e316c62f8cf119724bc40c88d0918d70204385872702bd316e68b808307820f0c84882ad054e316c954859f04e633340418d1707820f0c84892a918d6167c15382ad18b616c415080530e9a31cc3869302a5530f0404183c321220a9c1568d1718b64aa44804c5b807e4bc462d52a99a2e020c1e083c321220ab43a6879f2552316c01f83f918e54aa63a6879f07ea020c68b92a918d54c3609c815e98d70f041e19091055631ac6d452a987820f0c2d882a100a64c346664d178782020c1e19091055a0a9c68b932b0b3a4cbc9548c72a65f4cac01a8d170b3a020c1e083c30b620a8402989010e9a1c343cf807f07ea35d40888117194211446ec532d832e4aba995cd1701060f041e185b10542014c84882ad054e317c6738cf90b364cac990c3f90f421c3c03f9321022e11446825327877e0f0c6634d179a2e020c1e083c30b620a8400f801321220aac15682a719f231cc6ba803504e61d3438b8c73264e077499680e119414cb608893230181345e68b859f0782020c1e19091054e0ab4954d32b0dfd345e1e080830786424415382ad265616c4150805318be345c9969321255201fa996c3c101060f0c84882a720da33b42d882a1003e004c15582ad265a33d40fe9326a65b0f0404183c321220ab41538c5f1a5a33f41558cf119ce0efc367822f043a0ef41e3845108ee341409881171416284c1be845919c64bec680532b808600dc62f53298c22164a993c22b043a06e40b84d09826e04e467683271a114c963268624a64702840518d5525f6) (ReplayFast.packedGroup 6 0x2efc2788bc8894737bc2518cb3007a182409583f30f421d3c6c58e2f098633747158195032636e46418d051a2a383e15791ba9b1737bc2518cb3007a362c1f987a10e32028c30484ff1c46130466e8e0183ca030a6d1c7190185362e6c58e0e9a5f079469744a3894638aa555c6fb1555128e251931897c3156c2ae8bb689471824095818f0ab2157470087970f862f8425184c10096388c9648170894704ac25184f11c021e84395852b0ab6156466e84c707de43cc7198da29cbf079c0b04e338aae15647198bc90a622f4a719c1371bde01040b04be18256128c2788e010f3a1fac3d0872b0a5637bc2ad855903ba14d45f08cdd098e01041f790f3219e368a5f0c6090982388c27f844b1c1d128e70087970f861e8c3048be10982388c2258e0f09fe1294251800f1c37160c2194e019bde0fcc02182e51a292f862ac852b098e156c30486110976007c0958cdd0326320c02281951b72063c37a8be1024a027420c82a91c0243346a14be18ab214ac263855b0c12184425d802319ba0fbc8798da3026e099c6f7804107c61b34118822d0aae1b242ae8e1b0ac2305c617841f22d2350c1a68be1087e383c21686f304fe0c045c14dcd80ba16a42024bbd89ea306a304c6091bdd1be637d86f88c1338ac3048e330d7a1b2433a8bbd25b236e25dec0371906010c68a803d196604ac0c786bd043e0abc17083dd06f11fa612186e10ace1f9659186648c1304ac2ab855b0c124ccc71546099c66182430091348c1338cc2cd83f90f3a201c2ad85591c460fbc8798da30c0638ac312812b09e613d499d40598c061cac2cd83e3103a04dc3138625046e070c3048315062614c428783a502ea1f943f487790f0a1c1419b8059248d2ac62ab855b0ab213cc977449f80ce43e2095cdef1c562ef4659855b0ab204ac66e8041093e0fbc8798da3026e28a224fc453098d04ae6e68bbd1966362c707849f025608b42ad86c90aba130c2608e2f05ca388c68a84ff09a2010c70083f322d21e5c6a187c319ea368c836834b035a2ac26e6ce33177a32cc6f7859b05ca345402183f90f421d3c5de8cb305ca240468a4d63826e057a5decbbd1bde00f46b18e2f0ab615646e68e2307de43cc2608da319ba04dc99e4dcd893e358c6f7803d1b16383c717812b045a156c364855d09fe397c71584d11c0245a41f987970f8633d46d1906d0c260d2c1b2862c9ac737bc2618cdd0072362c707849f025608b410f84bd1c4638ac0da81b302721344700806707e643e43cb87a10b12423c395862d02ba0dac0ee81e31b9a0ec416e837b2232358a5ded357177a38ba8dfc44d084d2ef68df8e331b16383c051812b0d7a1b2425f8def1c4638ac33a803d0b360fe43cb8bbd0942155c2ac810b09de2f225dec55d0ab604ac2688e0122d2350c13187c30c02362c70783e7093e12a4379805300aa43e464185a1035a1d046dc842b0cb62ef28dfccdd1c66156c2ac8def0b3613248aa90f3237e0fda9abd3591b16383c71980a31bde166c1fc87a10e32030c0f493571b994d6601e8deea6af0b8c6f78d15007a166c37f4d8b8aba15646c58cb3015702ac21f50bd8e2e42f29aac5590aba4d4e05a843ea6a305249a7c6130649362e2ac855d0886386c21f8def013e00f41f987a10e3202fc08a8d8aa67b07949a74c978e4e2aae3ce83f2893f127c715445f88c2117c8a3449f82561af43648def155638cc64b86750b364cf427788a507e21e7440386250ab6156424f86031c4643cc6d1533d8aae29fa555cdef267a2aaa9a7c15d153f1c9c3ce879481df155c2ae8a9e81d703ac07786f2954320c43324a9f953e13bc5504c978aae1564553812b0d7a1b247158675192d4d362ee80e7228d33f61858cfca69748fc34e4aab955638ba9a4c0e104114d1e2ad855926494b2601181491b4633d421f84ff1c1d325e2778aa895634aac6414aab8aae15649644a4994922ac4553853315552ac62978531156104ae0958c96a68b166c1fb533d898612f466e8e2300824cd609c8a298f2a35143d0412b9452113409542f181e20bc28dfc1371b4528a699e8a29045a087c0da4a299c5e08b42ad821f0ab205ac99d81b9145214bc04d8b469453026c55e412b9c3646fc2ad855d14524cd460c812b08fe28aa9a1c7d70f314cf664b933d0ab62f0a095c231043e11ec0954cfd8dce1774122848119fa0f3299fd1b50bf14cf699e8367267d4d0624b85faa67f156c58c533d9b1608c42ad821f267a4cfc4ec80d9012e04a299fc30b16654cf6118855b267a4cfc1858baaa67f156c4fb533d81b2025299dc5570ab62f0299ac2310ab6087c2ae847d090604ac50f4a298462155c2ad821f0aba305c61b8481145204ae04b812aa37f386c2ab855b0aba46fc60b8c37090228a404b8426a37f386c8df931988a638ba8dfc5611c5533f68df878e992f156c53d4c93a47e1a7a62cccb30b2e32b499a8cfd0cbe327499d83f90f2e1e843a8874f263243d497982af05b2325c6478c591926169402a82ed05094cee021803719163164840c2af21e933f6659859719fa420299cc14b09754cd699a8cb2a66f0ce41b75335990e01042cb83f90f321bdc8408c870082165c1fc87a10e5632b4643932f0aae156c0af933389ea4cc62798bc0a65f156c2ac8135027204dc6548c990c3a12ea995c149224d)) (q (ReplayFast.packedGroup 6 0x2e409582310aae087c1138559007a33ec6f58ddb1af204bc17181150bde28cc51b82090a5e271a3ffc5590aba10fc04f8443088e04ac3ff8d071c32376c17191971b86213e3d0871919651ffe2ac855d087e027c221844702561ffc8cb87a10e324bfc08a8ceb022a0b8c0618d7303d236223ffc0b9043e089c67d8deb05c636fc10481e90ffe04546bc47ff817204ac118821f1af204bc2f789c68ebb065c955473d909e44da304c05520dd1766620852f188d004601d812b0b3217643d083f90021176601d85d9025503be0d68170802335e401d812b0b32001c2ac855d02121d3438b879f088610fc1fc809f2552376a004c1dd0185001e00880ef000e04ac261803b0b3218240044587829205c2084c03b0ff5002601d8599101a37d46f3865725d1001e00880ef097e04ac0848007001200f46eb8de119f620342618df51bce1654300865705b2355c2ea92cd0b0d042600880ef025633d42ca84bf01721b1411882270212375c6f08cfb1af220341f38601009e0b8c6df82d9016e0e6c6ab82650baa1cf43ff837d0eba36543b6814914a60c7c176827b051e34c2084c4bf0256165468a81090256165468180a3089a0fe466d8d06821304ac2ca86cd0d8a08c435e821f044e0b8c16c83dd212a0e6c5bc83f902121e8438c844d017e04546e14d4d88b23732084c12b0b2a12fc1fc87a10f3a1c6440380bf02120454300844d1c252de605180a11ab5042605f80c30212189c1d38bef06122de268acd7b1b0233ac051860105c60fe46b987970f421e748478719100e030c16c8d4b0212446267ac0ef002233d42618d8e99eb00440778cf50986384267accf5098637d267ac0a30256165c261844d1c3a0fe466dc115163d31ee22c84d1153531560d6809c986716942d18c2799c245a467f4be584921ba41e690db22c103be667803d0256165c1fc80110f321bdc554844d19aa17142f78cc28023004407784cc9553156c2ae85a50b4632fc8b48cd0925324a432c86571b6d24a6716865f1b751eb63d683f8904b160c2bf925e901f1cb43e584e0901b156c2ae85a50b461d0e69891691ba11be640688248ca70b646ab465187ce09dc0a086f881df24a4008812b0d7a1b2433a86511bae37d46f386570ca6203c69880ef1a62379c11685570ab61b242ac8c33187e262c26284f121e62aa46ca834d035a2f941958daa81df169413186570b2a0f9c27f8de1190603bc2fe8742901f37d46f386570b2a0f9c2ad85590aba45a46e885a3101e13fc6f083ef21e6320c6ca80ef0bfa099c3a1480f845a155c2ad86c90ab230cc61f898b098a13c48798c83155216240d6809b0692450a3b4c5050a06451a329c12b0ab615743298d310e6345a421246539bce37d432b85950b4a171c4078807098a320c2fe86248ca30044494812b0b2e00f41fc87970f421e643a8870f0e321d3c37b86510ed2196432b86531b6e309c2d28c5518fe01546ef828518fe00f40958597084e11ec2e28081263e05d411f819b0222177c3984c559c1e1fec6874c279c16028c01e855b0aba34ec8b48425035a0aa48ac8107017d1da601e859707f21e6437b8c27226d19762ad855d1a7645a46fe4651825619442d285a315dd19460958e2d007a165c1fc87970f46384463d87990dee1e8438786f507c6156c2ac91370cba194432f8dbb098a320c2c4876907de43cc1fd8da504ce1d0462a8d4719a7109420f81ad0552125c8ac4c5587f6155c2ac90cd1b9a13bc279842b154e06b4212476998aa1d44095855b0a9a15745778e0304c61d042ea85d10ba620143b48d1321f210640298c850b8a01fc8818284984f165c2c085a50b462bbc01e917495df156c2ae8d4722d2380a077c5570ab615742158c27183614bc2788aef02d603ba641c55b0ab24ce263dc55b0ab2160c2fe83b32672389a494c011025638c42ca892918f637ac1fc87990dee38a432b91368e63441c3984c7b807a37aa494c55b0aba16942d18d3f22d237fa3d8c55b0aba45a469f841900aa32023b1c71912510046095801119b6334c0518ccf0b2e00f41fc87a10e321d3c06181e919960b8c3fd8cba84ef13fc67a4011825613046418d150142099413b8e291c4238346f583e90baa165c01e83f90f2e1e8484787c31a9a4d446d081410c16129c008874109a2014c2d090f91bfd09de09584c11906345405082650172089c36287631c0e382c6eb8597007a0fe43cb87a10f861d3c3d8858318f636649a8839b05c609dc6814c7b8982381c1f48e0b0ab615740a084a7002213446fb91691a6a015463d841908a91ec63e1908f07d202841328d4d26a236640a0860b094e00443a084d100a6168487c8df68ec717546c58de109fe0ecc3da87b10ec61bec67a8d951a9a4d426c5c5d50b2e00f41fc87970f42423c3d1874f076635349a88d9d1b161fec6854d8b85c637141be91189abb05241924d4d86f644ba68acd571ab635746b08597007a13fc1fc87970f321e8c3e186f7076633d42bf8d4d0c2618b466ec64d226d320e260812b19060b6467d8d111a16340c2cb803d07f213fc05187970f421f0c38c8cf519de184c0a48325071633dc659c1e90185320e09582dd098202e410f82270ab208246418de11bae37ac6df84ff03d22b52641c03b0b3218261fc84a380761f4a095c4a30256155c2ad85591c56) (ReplayFast.packedGroup 6 0x44c08b8e8c9c5f38f408a8e529c573f54714ce6902223aca711c2b32375381e30b83249bef157407c8232932309040cd489b8a5e159a44cc8991136164a331c4ef0cc525f64be84f1132137be29d902c9b8b0c24072848320fe43f2595c6e91655366607384810bba11926b9c25d23f5359e37693029ab3124407c8d5384b217ea6a3c1c31a6d34fe11e81ea9a77091c23f92a09a6f08f40f64aaf86a60d4455746638dc2198a69ac7fd0f264362699ce1126aa359a697c6030625348e370824324da137a092c5bf024a1dba68fc7c3094d323e26892d4824b1f4c1fd85bf024a107a357c50f0d5e1c0263cc7970dea101c00683f6824b11340ac8125098e28e62ad8559109b184425d4125909a04942cb813507ed213651c884d024a063c3e9859700820fe43d0874f00020fec2df841f092e45346878451021232b251cc1250fa6165c02083f90f321bdc51c84f325ad28e60ca8001109a04943e9859700820fe43ce87db0aae156c63c84f7186e1af42ab855b043e2d2415480991ada438c51c830b17fd31e62cb804107f21e6437b84f525ad21363e983fb109904963e983fb0b7e109463c80010ab615646478de1097a184425d8125155233ea092c135002e37ac2cc803f25a2166400080651bce1f4c1fd85bf031e06546d582a9013a107c0928ca503ca1f12647cc791bce1f4c000855b09a22aa467d8c8f032a36ac1548b18991f166409c92da98f316fc3b748258c2618b23e2c03f215511163e5882e8003000469d400b89e20572000c5590002156c1f790f31a4e1f4c69885970b7e11141fc879d100e1e6437b87c514664b1c6a381370b020fec20f84bd00160fdc2cb84f31249002e69f83f90f421c643cb86f5080e002c7008451191d1f162c084c118f244da222c0410086004467040019a62165c3e985811a72134422287c50df61e943ce840700020fe2222c7d31a720fec2df841f088a323c0038159089a131a222c7d307f616fc20f84d11a62165c2228d350b020fc43cb86f50f46101c412800b086613fc2278d3e888b1f4c1fd85bf088a110420f44458b7e1f4c1fd8445191e347c0034445888a107a68fcd3f26aa347c3e983fb0b7e34c420f859700820fe422287a1191e1c646974cbd826e180c84c92c698f3351c32b8d3a984f00cc98247d38fa6165c3a147d398f231943e9880d0b7e00443a18d231a660fda426c5bf084920362ad855d184d1f4e4068d8b07d231e463280350e861f4c426480d98f2319401a855b0ab216fc1f790f3101a32f457784c114664b7c699c1930cb932f663c8c650ab615641f790f3101a4bdc3a588070c06166465e47438ab615743a14d23827204dc6918d8b0c3a203266dd0a91b7131e666d8c789a47156c2ac8135027212ec6c54cdb8ab615748b484191a6e336c2f78d2299b715742ad91691a6216fc66d8a330b2e01041fc87990dee16042e24cdb99b616fc68ac1590edd336e699858b0ab615742df8aef0b2a345466d91690cba34c432b8d5302b20044670804322e9354e5778d15146601048ba4d158ab6156430086031b1643cc4064cdb99b633fc1308aef0b2a34cc2c485810b7e354c6b980071466345464180ab1b1637dc1f487410baa0b7c6ac4d7399b633fc577803f0b2a24043a58807197b32f432e4d538e8a165448080431ba1340609c8d009a67127c63ccc7919fe336e5548d3298f316649128dd095530a948dd4a5389761322406c55b0aba36622c0c5a30b4a19742d185a50b02354c57745819ae6168c2d285770b0216842ad855914a6362c1f790f309821844554880d0976010409a801f07f20fdc87c8797032634cc63c8d970266336a6e1c7090e4936e601f815e99b74c8466d4a538b4616942bb8581101a36e42618aa9027201041fb83f903261e5c63287c3094e13c46b985770aae489458d82af14a536e6406849d0aee16fc2638159002248945294d738b7e35cc0088a530aee48944064d738b4a168c6ad865d0cbe1b242df86bd0cfa08b42ad821f0ab215740ac8195036a22946b98139026e362c8798d999b2e45a46934d738b46169432e8d5b032a15dc6b94d8b8ab6157469c91691bf535ce1fb880c98cb156c2ae8c7922d231926a9c6210b46169435e86c90b7e354a6adc55b0aba36b48b48d2a9aa719d4970865c9a2b156c2ae931699eb11442134cdb8552450a65cc7510e0d30ce02580e102e12be602190b494a7156c2ae8c328ee70994176876c8edf28cc008800702561b1411384c10ede342c645844b08a6340c67d8d110b2e0fc43cb87c304ee33bc9a882e724f51dbe519800702561dbc5298ca50c9a13042298de11bd6112c6eb84ff101a16642e3880b10261e8c3e1874f1202000c002929508651dbe5298af9146604ac2cc84c1045a1b244068de11a6232e41a58dab20da3654305814106560c4c3b78773210a1d2c1438001120132e60858de71882063c0d68c7518b300d465c4c418aae156c5bccb79266229fa5bcc4ef09ea29ea57cc55d0ab645a45298007194a114420f4a5395ba04aa055c5590aba02aa519c011197604ac56e8cce909f344c20f411d848e04723ffc6bd0d9219f22ecc3230739027e2ec8af88023001c00882e5194900461728c58800f04ac2ac855d000e4d540088447088610fc04f8a330ffe33946b08d5705c6465c4278d529467)))) (q (q (q (ReplayFast.packedGroup 6 0xe845f94a97a6da2a5c5528aac952f13d42798c3695232a4454b940b28362a962778aa4952f2a446228c3b152d2a46601940b283613bc548830714d5502e27a84f32815300e6228a9709e2300aa15c5b3082950a624b9414a84f184c191542581f211ca9dac631276a137a304c59f0c1120de3718836a73307049cc542387320b4aa10c07f006a00cc7614c6395120d4c54a4be997d2318a5f1c6310c662f8aa0fc249047a090c523541d95b22ec41d38bd697df008c1924a97952e2aca573cc1115ce0e945f74a97952e0c1c538541b955a2a4c1838a6c9c6738cc85653afa78a4ebaa0cc90f02160d5c4465417952608dc57253fd8c264ff2601cb87060e300aa05d40b170544b689685b30849505606c812ca8273d9c1768f80a7df1b0c363858f27dd504656c83a11745501e36786c30d9a1aeca03540f873a0ec2622cc4518160c1c5c4540d979e0c1c5b5540b986e0c1c5ff54098026005408254078b720a82a02c4ef14d5500e26384cd2803184431653ff87de13129fed3c109914d6e1f7935aa7f7062c9e0834ca7f30c641b953f784460e729f0c21927c14fd683a91aca7e714bc0e190a6a7e30d545b053998a664e6492e53ef8c3e12d401653cf8a824f3a498c4a90f861c1a0ddc3550375225644a835512614fb629584caa4eb09b4135826f24e94fae23d8426a7d316242f453e7a182137a9f2c1c10e014f8e1a48347030e0a72935c0d70a9604b4097912f24d6081402380f4a7c308a409750998d861b1c18c8b23a1320d320ddc24327422c8c0dd53df96464e820ddc4f50dc206ea9eec2a1056d4266110839c8eeb093407c80d7092204ba341c4b1086e14820adc4f50486153c319817507721b7c29985670fea1fc43978779257620040cd9099066e1a0c0ad8033062a015403f870d0ee9012e0258170a7b7152c10553d984d609bc1a353d78b56173a9eac385074a07048ce53d388124eaa9e8c5e30b25326e35d86c71935097612e929aa79f12c481653cd8d764e329e5c4ad09d14f261b693bea78f164c0c083ef07d613b29e2c3ef07d613929e1c62b0b254f0613783ef0c3a164a8d9c35b23660a2441653bf8d761b1c9dec5cd0cf906ee2ed928d03762a829ddc6bb0d8e060433a861109d14ee61a98aa0a76f12b426453b58f9620bc33253b38c3a13229d8c26d04d64b229d7d07d09d54eb62569120a75712b427253a9895a42ba9d3c4ad09892dbe0ac8b6e9a6f08f44e045659a6e15929d2c68503861a7c39dc73b03d52b6e56d91aca74718cc95d53a189ea4e7e370856aa73b062c1a6531595b64c52914d22925193b167628568a737090c11f89daa733439c2b34d37a1ce34da5a6c4f116991ea63d49206a72f05d436f928d251e17bc399883515414e5604b8a5ea72714ec2b65391842e14925f4c35706a22fa29c7d0c1033d458629983a722c14e3624a9202a71705d4916538982ea42628e2c6e9238a1fba9c3c6e10bb54e1631884e08bb7090c2ed53838dca15aa9c0c6e50ac54dfe1108526a6fb0a241b945db866e13d42ed537b8b464baa9bcd09b03194dde1c98232a6eb1b942f8856aa6e710242f4537188fa4a32956c18b069534366868744a40f16a495651af84760e9c41d50bd8fc61e2a37ec03b217a4bfa107c03b217a03020d0c1c3235e481a0cec1a1041e06720dfc1bf0df94dbe8b490ef05f54db66228ab3187713c461d536b977627f423f8bcea5df44049775369812e21029b3c10b134e0d544f7536582162e5c1aa8a80a6c727744eb936188fa276a8abc06d053d34be8ab8d2ea5df4bbc097535fa1760d329aec24324d94d6e257802ca6b301c414e5357892a109a41bc3c9106e199299ecbcf09ea2a0299dc53f0956131299cc1151cf94cce3198175228d4cc6032806306994c8673c81111c8d4c66370824309ea15aa841c70f26210a1684182848f531d543d490cca62f045c98f53078a9613328c8d1910ad54c1606089ff07e14c0e84d8170a603044498f52ef81f217a28b0d16121b61fba974c25921c54b9601e92df8b4a4a0a968c14f09751f963f2856a818b03142b54aa18c661992062c7f50c662a82060c0c500060302966cb230ad54b2607b82fa8be31fdc40a85f0a5530bdc2f4529d806e01546f48cb900fd4a560bb922ca5230584942c00f018532c609b8d2e8ca3441c02a87970f421e643a8870f0dee32c223ad0ef08e9099e1338650a507165c49250a589e642928bdd2b922f549ee2a99282a31f090c8c7525986124962856c58f2159436632090d8989f1654627526d8a5a4a423b2c5df0ec9497e2cb9306833312040cc525d847a4a72904c6e72411422695f9088a4ab16ac2c9489b847a226a6e2c2471b89351e2978d469a4713bc69152518b2e4612923c5a5260142c601c90b0a45700f41fc522387764b9290bc30b250948162a5922aa3f7091c90b4e33830e38ca684c0431a11186e320861a870b0e941c25197847649528bac23d24a120fe12c883e8edb09943b647ef8dd21fba6f7c48f1bdd350e0ac8010800300046a1512f842e088c09751078b2e0fd2879c59b07f143662c8858f20fa00b420884eaa19f10e407e8472a16b192492e50ab8a664812854c24f244542663198334a0ff15a43dc8464a05b073c2924e3d84420864102406b80d608ca719c28f069538ae7158e2f9c5e) (ReplayFast.packedGroup 6 0x26ac03b8bf30d7642a4436407797e61aec3638077142a0d6c1ec90e307be0ea411a821906920c3c0ad8a2b021a2b241848ad8821b042c0878bd7179e2e8c8d1810c821f0c245b889b9021e2d8a0adc9a71376042c4f88a0113f6043e1c290c9021b1b5c27a90d480f31f444e083a5141501de5f98079073e28541d4810d021628ac03b8b9706122d8203bc5d700ee05d41dc8ad916da2e8c5eb80e50382123c36b8bcf267a14cc853407786aa01dc9e689b880ef120c03b410d934e27bc4fe85d702161aec08684f5271a27ea086c10b26ce043c4fd89bb0dbe28044f189f1021a20f48d6852b1ae5043e9cb815b137504363bb8781066e0bb41c340c5a7ea0e1a03cd3cd0d7601e41a783d914ed01e606289b9018a28ac0628247021601e45f986c3021e043435d83dd042e1b0c16c839b00ef091c9d087f10a9e01dc5cb8ad916da2e8c1dc817501ca4f92087c9ab018b2fcc4fd810b17e64d9c41a886c80f316ac4dc85ab00f228141a780c50d760f7411a810b17e61b0c3998a2b021b120c08781170dc213d40864733945628141a78a2d00ee2e5a2d5cbf313f601e4502834f018a042c5f98834818b01e41b98a0480f301e45f9810b0d760ba413685bf0b561ccc1ee8219046a0f641a785e90d8623fc4f289b90dc226fc08b810f09062a5c08680c4937f1f944df49e58d8e43aa4dfca2b00ee2f0c490936c91ff1aec2df873307b20d3c4fd883594d2269a399c9a916fa2694a0f86e109ea23cc1aa8175154220d43fc873327424a3c08b88fe91e7279c4f2433f857e0cfc15d47d187460e9c4df407991e64f3403c448f8fa2123c2ba407980f226e2498ca03060a2e32479cbf300f24f344fd48efa01a195c80745dba016417432c905a837f09242b540798d7601e490d89ab037d15964988a1c837f2fcc35d80790337486c4364079821602e45f986bb142a42a403c83d921c60e7c1d482350aca286a03cca15069e0d6c5378a2b048e1aec854810b0dc2066c5f986c309ea01e408b810f090604362af854f16da2e5c9b58ad9077605d40cf93f30e5a2f2c380853f086e4a6203cc24727421fd43bc87f10a9e01dc5b68b9715b20eec0728175145a4e2438082e105ae0c3c0e08397174501de12393a10fea20c43bc87f109ea1b842a7830911e623bc5648b61077205d49cb85db27122a848c8810d00ee01e46f481370e0206fc3aa4a6f942a042c5f989a706b60d3c534c4f50d7642a42eb89bb13de27f49cb815b82b62802502c2bf05720194a0349e7940a0c2c4f34a67935621b2516c6e12452176a0cdca2d033628541ef89b9145a1aec0cd8a1521c608d41ec83a9073e486c85480b9021615963708a2b09ea15945eb8ba327322b622b2c30909062b245b1856516e128b635d819b142a486c5f983df13f602e435d90a907b20ea4871823502160e7c50dc6e1134e26ec4f88a0109ea4e6250ac9ab14291f96370863109de1f9250acbf310d9281e08589f306ae269a502ca0517bd280e608830917011596299856493cb280c4f28a0694132824971835706aa280a504ca1b136a0d445044a0586122dd24f6c6db20fd27ae50083a71375031655680c509062a024f4c87b060e21aa4f3c30516ed279618389e490db21b44f149ab991a0c2c1848b64833703840cd493193da0c1c51f47d1977605d45cb419ba79a0ac41a785ab0b7e2fcc35d85d70d8e0b9c2f487d106ce0f7411a821921d6066c417ca97105e0c249788aad280a26aa417ce2f145a2ab427789ae8337066c4178aad12622a02417c10b105e26e65b58309179d20be498882f1785066e4d3810b13f6278c4fb83bb03351f462d585e917e61b1c4d48b7d0fa213bc27a89a5228220de41b89eb13d11f462d585e905ce0ac415a834f0b7e1b1c3e889a506c2450450288ff022e120ca0e8e6091ff26e4436c9fd060e27ca3e8c86d0b5617a42df85d704861f444178837126223fc182895326d923fe47f936c9263120c9ba4837942a0c241828c00905f1b8412190630c62045c9ef86648fa3090c2d585e905be16fc36185d70d8e26e41dd819b13d6102427590b509ca08849e0839d0fa2286450389c7142218cc1d088368fa34dd423d842083371b84121854f20c618c40bb93b50cca20d441787f90fa21ccc400856709c2066c280860700ae056409c8931284126e64f389b922c227b251ec9a7145729941848a80942b2dec1858b8493d728541838a2a935326a44f58c0f060a2e2a4f5c9eb16fd26a69e98a3c818b1b8406282470ad61fd44188aa115120c2453340c58dc226844d4823d018926ae5598a71061226d24d2ca6f14d226ac18389a496fb50346048a1706122df2502c6e1140a091c2b587f510621994550863117c60c2c5ed4a058dc2281441a87f90ad6092469b4a058cca2a843188a0494df2a544d9830514dd2ab65368aad061226c2529c53f14a54f4e4f58a1aa6db1b1c9e993d0a5e32e0c5c48b8789e22e1a5c1c4f509e62e0a717c18f25e138a60a584c499db103403949239c5e38a213ac92304e915960e08564988b22541a9888e92b325641a8894097e70264a144adb8a662b6a5ddcb6d15b22eec5cb8bd717e62e8a61dc2cf016d2fce1dd823703821b5c5f9449384b603e4249812e986f0abc152834a98070d24154834c97e71a1c319855519d91b8e37183c8954b)) (q (ReplayFast.packedGroup 6 0x11dc21e851d0a26086c1178fb9099932ae1f78c31090a154c2a78409081625d42588592994710248a086c708e130d60e9802c986315542a78553182e4cec2424c158a7e13124f3c22308da14a2242c5550aa2154c2a7847b090a279c6178c1f238a2ff627384e504521b1c23b4af18dd64e324f3c4850a8a13123ecd241079112162a885530fb230d423d84850aea154c2a887d917fa000c3598211186248d457883a7182a14ac2b789e704b60c2c5134c158aa61f642a8848508f630c42ba8bfd0a8a15bc12d8a270616361a3ecc4850fb210242aa8551184a155423d8003090a1f6420485512332096c510923515da15d45fc86b304220e9c61087df8616279a3ecd199043213ac35c938c8fab15542a885530432086c8a88c150816178c23b44858a9e15444c18555183e154c61783ef08f647149b6847704522f9424290ea8f8308a427647bf88e211cc36191088f5b076490e468f8d1e164a320c0f908ed122e2d684858c82164a001c7c10916112c0018de50f5a3822001c5950aaa15442a78df3235637543ea87df0fb21e8c3a787bf085e121400185ef19d1122e3e08595091637946558d65022a360a245c7c10b2a37cc8d58ca309161f6260dc5550aa6153c60d8c170dd615b2674c2e5104e33a23d6c5950aaa153c3d682e505be34641fc87970f321e8c3de928f090a17bc6a44d198aaa15442a78003008610bc67487af0bde1ef424247ad8b2a1eb46f98caa8f5b00f43d68d1889171efc6bb85550a9e17bc08a848aa51f15542a880a70baa10d28e2c5550aa2154c2a78c2f0812307a8d5c5530a9e46aa6f9c5530a9e195c1f8934309ed34662aa85511a313636033841e9acb15542a784870e5e0fc268cc0a3085d1f063e08df2996b052c01647c18f82489c68c47c18f820b9465a47c19b1a045401e85550a9e121c3e0871905b24bfc6b243138c160c4a161c37d05da0b0a8d8c5a500aa1e5c98e875124f146763728568a0eb120c2408bb8a0cb09248e24db784ae15ba6dad06505412f9632284ea979b0fbc257916693231674967482b838246741c347cd8c321854369479b8c821b4c30c84ec8f1b1b5c343838720ea1a7a397c7bf0f351a0e307860d0da5199634786828c0f059c0b791668bd703c48d845019b6e36d411944df8dd209241e6878d106218c433287910ff215ac0bb8bcd06ae18c437482490a9e0ed423e85ef0bd62f941e6878d0f121cbc3e688011322470426f86070a0204e402b882a979b0d5c374824925164a3c2f78bcca55318ec953c6390b254a762ee84810bed473e12291ce8e3f091407386e70bba120438f52998c6213cc332523d86ca47ca914c63d0ce9487e31e9213881243ac1148476a39f473c08d4a2d861628b28e0c17709e64e1259bc6ed25d12c2e3728b0a8d631b7c2418b0b0fea1fdc41888150cc21ac42fc4b0b848e120c2b549dd8c7a13aa4eac9d5161627741828b36a37316dc36951b7a23a08124eac9d506160c1c4e649d596060c244ea51b58dd615c20b4c16902c60f0c8b38233039648f28b0d2b9005a459c0328300a25b09ac181512b848a2852426c4cd109a131a2a4c245079509462a4825124dd437624092128b5709bc0bd817f0b5543561d790faa193062c85a90af1ae64d7a6a0c17f06f10496092812a9803095c46bc6eb214101ee08888d700f52b0e13080551a8209ca55ccab515860c1c55c4bfb827204dc7f54beb83ca07a47654b3b87d63002571cae317d60e945fd4b2d95722cec1d28b2ca18b0bdc5704c118dca1b6c6084b39961a0c1c59c50a780660fe2831c6412795416e1aa9388a01f19049d54fb58bc2487a7c8c03721e53ace37590c49d331a3c9e74e618c824eb272dc649255935ce2dd93588c37061430d47698aa21da269bc5511f69323627792a6988b27948954c0f93ca44b2600c5b30b252ffe370856697eb281432d865f1fc52f8e9fd90ae97b7069c1194b4996ae2d242798a5c97773d1c7598f911496416a5c6cf03244e3f0a314d2c10c512b860328ae097171ef43894b8589e23002515ca2b18152d3637291b70bed2a265448b3494c3297c52a8307149d29665a68a6109de29625a6c4f5169920864108a2c970313c45a54b7f8dca17c42b445b58b6a4aa25bdc2492381119e2d984670bd128568e98821904228525bbc0a725e92dd601e913496e30bb494e48d7a18e09ca443c88711ae13c446f4b61a44e3942570c5b505392abe01b9134955b43742ce859f1f992a265aa830716112a1e7e592271e1526fe020913491ff26fca0f9416912b2abc47f8357150d21b644a886c94df070c2978d3e94d33a347ef8f071efa292e2cc86fc945b1b9c1e64a2b97fe13cc5494a1d9f8e286e9138f06912b31141ab8894942b1b9c2fb4a0ba36a17d2502cfa91fbe19647f04a038dca46e24f3c6e70be620848e949e587d610924e0c3eb084126fea0f82410476292a4d5c15509911cee34381c10e761a824acc14b0c3d24c68ba90c9070d23fe5578be690db25644524835906a0e8c1d38ae0906b2bec1d08bf48fa316cc9b94733a75a4f1a331c6e109de4b3433145ab8646163c83c419b844208a405b907880ef01dc35d921b1356066a247c9310616280a0cdcbf30d76066c03b42879d32044472d415b84da09a4174410f80ba0a1a086c5bf154101de35d80772152) (ReplayFast.packedGroup 6 0x2d8e9e19228963f091c9cf4aed82fe455a565c64927391cf639e91069593065c9884ac380aa3492139c27322d1249e493810895670a7c84880692129050e0a1873e953b18044c84a9b8c7e48f2516c367256120861a883071041068629881a08a3b1bb428e471b847a14bc8ce871b0a1d288604d8097139d287e88b862c9417079c56749e7814632ca3c7c78f102a4a724c1c1250d0525d62ad925a8f070e1c0e089310f0611ec39c812f017249724b8c1cf22f1256e185848114291f7e0c5864921720d34144837883a7074c25985228fab2fa4559407f80ae16a403f8cb924f11ec62cf922a8ed7011c65a431f80460074192831f2176162485784150832425a3b1c3b902ea1c123adc21d045606ca3a4c0e721b914462b4871b0a211ab603282fe8d13120c50590fc8a3f0d7c31f867c8a1b143c286868908610f9e18485df0dca2c2c241933e862705041894327a6f208ca05ec9ff01790c4621f8454861b165c2cd906085871d8c06042858b16173a140c58d0b9d09fe136912c84e742bc83b40bba16a35cc72d407b8c7e0d22006c03903c6030a004c009073e35d410e82250786003416c82e51aaa1ab4650807b1b2631dc666820303c62b2203dcca1073e020c1df821d044a0f041e1837d05862dcc3ad832b210a36a403d90f5199a080c0f18aca80f7020c15782b118e637a46f6400d801235d41df83c3001a1ab416f82d319420a0467c803b0046020c13987450e9a1c5c1888d93017609fc0ee8283031e06b4639805500f50a0e011801502e109fe67c803b07860efc35692f919be374a05dc3c3077e1ab497c8dd301460f9c1cf808304c608741e083bd199a454c0f1813701761bcc182827f15bd0a066ba800d0d5a0b7c6508d7519f200ec139874d0e2e0efc1e186ad25f2374c05180bf001236a46ba83c7077e0f0c35682d30046020c1e083bd06120c446c9832b17bd003667c8009077e0f0c1428d5525f20b7c6e982d319420f9c0518ca10076008c04183111b260c3413982830e8a00343a8828086230efc1e0831e861b32846ba83bf07862d8c041803b04e61d143a892071b9e0c445618c73061a045420c8dd8861b1d243b5874d0e2e0c341d080ba850b0e7c1df83c305820ba405c83271b260df45b140099aea020c6de82dd1aaa1ab40048c7300aa0b9c1718ca11a2e147c67c40099aea36f400482dd01060b9c1718ca119f24c8c01d8284801336f46f682e705c6328467c803b02121d3438b8ca126460efc1de800907610a16142805d0836373a142cd5501060a14356c08305da3552355cbeb1cda079c74342d792b634443ea8d43002204ac16b847b0462087c1138d890bde0b9409782e3195e08146e4811503c6271a1f1c03d07e50b5e70c8deb0faa04ac2cb895b1a22004402083f90f2e110c70686ab195e0b5c6b080a707c50b5e4ad82d71a211aae6f587d50256165c4ad8d11002201041fc87970886383405183e305b235821f1cdeb12b634443ea801100821aac09585810b2e0f8c13285d50de61d043d886ad1bfe38c402e81248fab37ac4ad8d111c46320401b83f30f42256c68882e5195e388c64087190faa1f7a4add2271bd51f7e05f92ff014635849aa8e0c87eb2c7c1fa47d582223622355c139026e1aaa356c6030c021aae6d093471c4114f636d93148a73010c0208eba8a3f0284142c51f0af215dc14282c48a3f240428c87450afe423c16245199a1a2402255c51f0a32131a242c533047a494a1e6cb0b21b628b212dc63d09c90846308912080071f7c25585450aaa12142a8847b0fbe15d45fc80030c421ab410886ab0ade36dc917856d04b62a7457686eb1442308c6108c2506160d5c1d3934b079912ae23d87df0a7a12142aa8553095625c410c82570a7245445754539a2a211ec3ef8575090a000c31086ad0aaa0844355855317ee307454d83a70a72306c1ab87d4895711ec3ef80030956183c3088539272215ba29ec53d245d12ae23d87df090a15542a98975130612ac4ad498388f61f7c4ba83ef0b2525d64b882170a72149435b856c92e314e42b747df890a153c2aa8bb883af075c61a46ef8dda19f2289c68f087a149a242c513090a11ec29f86ee8fab4d2c37147c18a8a36da332c25907ad144e24285510aa6153c23d86650a2630ba332c7c10aa615444b889730cca11ec8cc87d50b251f06242847b0a251efe2a291e28ccb1efc33285530aa22efa332c4850006184435d86b908f6102433247bf8006184424286bb0d6e11ec21b847113ce1d5a332c7c108ed12163df8665000611ec24247bf8cca1024332900f0fbe19943df85510a9e260c4c2847b27a211dc1148be50b251efe332847b086e10243df4665943e1f7c2a7855312ea25dc2a88c2f17fa19942c94bfd8aa2153c2a98c2f086e15442a78553185e11ec20587be943f1f7c2a9854f0aa214fc61747df8a8a1f7a242c4bd09091f7e23d856c8d67076434983988a3b0dac12a83da8793324c1e4448588122ff221ec3ed0b25000e23d8485087a4e4c001843d090a11ec35c853924fa08642b745138d761ae4909400388f610f42ba848500061acc2aa82110aa6144c5fb8539245e15bc60e8aeb04b630641d387df143d144e21e8def090910f621e8c15090910f661884850a9a154c2a7847b07de32ac21084ab12ea12cc25893d108e2))) (q (q (ReplayFast.packedGroup 6 0x15d418f821f04621b341ee8301073e42a41d485c1163910f61bb86ed083209641ee843d04620b9c097443d80ce106412c843d0d3a1b1c2db841501f247ba34ec43d06ee0ef420c85751ace1bb420d851f04b24ba41a783dd073e268c046806707d619d43108d591aa643541d4942b082a03cc369858d005a1a04888853f0966131c0ac8ab716422c6c372869d23421b9411e853322ea1cec23e8b2e887b0c7c1bb83bd083215d46b386ed0836147c12c92e9069e0f741cf89a323760fac2ad840f081218f433a90d50752344484e88df118223ac454843d119d268e20d83fb07d6238c52f8b291346103c5b149a396aa090c03a8b4b170233e24b8d2271d590f56469885b060a23021bbcb1d063e10641bb83d512e24b2416f919292e30ddc1ea825912e20f7435b8665011a025c20c80d907d646ec174826d05be44bc09780ad01ea331c1cc831706e925c61ea809706ee0c7c20c841b073e09642ba83bd05c60b9c16e83a9075e44bc9f08df716422c4c0838b1b15fa10f45628a41157613d423e8bba887b1a1c299823d170a47ac17685ef1ee2489c77643d588320ddc2ba843d07aa0e7c1d483af0b83273c1848b0f16122c049248ab487ab10f41ea84b786122bf21eac43d06ee0ef420c8575161a0f541ee86bd07ae0d3c510831f00ce01d41fd809d002a011402482e9198e170c9cd85c1081250244b884b71596062c9bb497186122c1458484811b321ee498c45c3949e0c244d143d5887a0c7c586841906ee15d420d806700ea08d410b8219043e095404e8015003201140248cc712e2276435c86b707aa0e641a590d109d229642e149d987f60fac1ec8bc5069e170420785928b831704649497187f61aec3e883d919260d3c2e0cc1513b20c24527443d863e48c420c83770aea019c1fd85c116be2d645a289e1090636643db843d0fe22f541ae931914c5170618f923108320ddc2ba806707f60fac2e089df11ce288c5a18b570bba039c12389ed0a6614b45628b51049e0ebc4b845c186ee0c7c2e0843d19d242bc565861d17660c9225bc9d713a2276c9b889a2887b17042078377063e106420d806707d612dc1ba843c94c330741ee443d8836106418f83770b8248c421e862d20c6086411483d705ba0bea25bc09104aa060491884b705ba0bf436384e9280210f62ba843c896f0f7435c86bb09d24ae425b917a8b830c7c918841906ee15d420d8067082a1624316843d962e273c58d84810b810dde21e831f1a22275459c809706ee0de44ea809714c2106420d80bb160e46ec27985c286ef275404b8419083621041bb91bb1a2e17bc80392271e49345e78e8fff15ba4032688d23100ce0fac04693b1259203dc1668301005a1b1c60c942a97c7103c3248be297ab48c472d942b082a0c042db8bd4863f41dc135831f15f12bb658e843d95da2c5218fcd730832425c2048067087a0c7c04e801722b2476c612c44710992bb618589ce863f0c7c03385bb21f235cc696826b08320fac048802d15da06b40d78d1105ea053c1398c25212d34461f58067063e09ac048802d0b7635cc5cc8273096e45a2576c5bb15da41dc13583eb1a220d2432185929a230fac033826b0b760c7c048802d20ee0c6c2c94c81a6723d1a4ecc9a3182a276223ac6b921c50c7e2dd8067087a005404e8aed1ae603ec01190f920ee34b420c8c81212a0b4405a80b1063e0c9423a8233035e42e2640c3eb04d635cc8998d730bce45a42dd8067002a10f404e8aed20c50c7e32180fb05a202d4058831f046606bc9004c25888e131a21ec06704d60fac04680991ae641dc21e917b0bce2be66119168887b106404c8d7301b24f848c9806704d634b42dd90f920ee025c6408af904e6425c612843d0c86184c34183490cde0de2686c31b0c3d2be604c8d73004610641f5806704d616ec3b58d0d15f2425a686c26b013241dc8b486491831320604c8d7304d61b1c2f38c1922d1031e933824d046604bc063907a95f32be4604c44709992e1636d853301892b9ea088ae6952b2a545c28c08970332045c08b5496832d0423f8b5499f318d40bb938f23a933a6565815582aa42ba66fc21b199b1aec84a4cb98dd6466a65acb9715020d445d84cb38d8e1aec33e4caf875e44e2655c6ed0a3d12be7909227200506160c284af17d52d265be89a509e220da0b4c24b02d206d226ec17709e2067c86084dc901f05d412184f10c6a203c0cf4b0796962c1c1838b3294b329645a44ca189de2c6a649cb0706122762586cb0d0612277a640c099272931de2db863d082931ce31f834c986b27fc618c03d022a4bfa612c4470989308e1f5840f2752164a610c3eb081e39842c94c1d84360c0260dc257214130661f5840f030a13a425bc4b70b25294e52984cc95f3184421e42c38b2e04541614a9f8082232654f8d00918b00f405080bf0e221c6484787a1058a15e41fc468b8f421e52327cd7320ee2e6485c91688bff01048c145c38b863d1c2f78f548b87170c2f785eda44e41422e1d22720851706370854f061223144648afd17662c4c60c83b70b8617042f68c1b1616410c82e87f10c9e46ec4008f470d1617fc57c4c1b8cae412491291bb1e99306682f90470b3648948dd8f4a982b13cc0bb938f23812ff6279810a97f303dc1804beb8c7a13a25efc0d723a12dce11e852f0ad1) (ReplayFast.packedGroup 6 0xb6c489426587d60fbc0b984db09ce24520d4c0ef07da09940d49227208109961f79227209506a6077854b149e06a427f89188353489c82740ef858a06a479583eb1e7a0fbc7a783ed1e863cd4015801b04ca39f40518475001a030c0778ec303ba3c840b88f07078e4ac448744758e221c643d187a107f215e40518431076617c2077c3ed1e86028c1a9802b003600340618ec303ba03ba132c26505be3bda0d4cf2b1e6a0d4c015801b007a010473e8ec31e0e03840b881ad03523c841eb8474858b099416e8ef684cb0fac79e83ef1e9e0fb47a18f350b1e00ac1f08265014e17543308761058a44641bd83251e2e0df479586b102820fcc3cb87a30f861bcc21883ff25a91ac61758f3506a600ac00d803d008239f476181fd02e23c1c1768eeb01364592330c3ed1e86175405383eb1e7a0fbc7a787b3086610c427f85f188b23d4c2268f4689370e7c1e3890f09231bb41ec4475878e243a1f3c2a7053d0f362ef85dd12d62ad4481435392420fac21287850b9a270424a88d9091a125c2df847b08ea0f9c1a9802110be23e43c188fc86a70fac3c28475084a17344e0849511b2123424b85bf08f60f341a9887110f217741248a02879b25ac4ca85dd16f50d4e1f383eb0f0a11d47e78e5300ae3f1c4e0848d092a10942df83cd12c612441a98cfc879b091401b83cd0d620d5c2cd8c908923258c47e893919fa0a241a78357105a419c44f43e787d61e1423a8fcf1ca6015c7e384250b9a270424a88d9092e16fc23d85df0bf2206441883e710fe4c7c24d859b0cc10f9e1f3891c88eb0fac21285cd1382125446c848d092e16fc23d849108ea21e418488fc88eb11d41f388f488eb21c42ee85f1270211d4441449b8c5e18c49e2887289230fac1f78021061621fc43c824927061fd441893b910ce34742488873093621523c2c3eb084a16fc4e0847b092a125c24688e110ba239446a86e5048e4e0c1f385dd0fee230c40a8021061617e23c1cb0b0bba4cfa087c5a9021d126e1ab87e48923163c0158361051243848ae82cb064911d629585330a5a237216dc3eb07da0b6a1c3c4d30a1d0b6e2489424841b1bac2a2914b161100861c387850042243a04ac0d905d1008607b82591766008488283dd0d76473416088af125a242c48e83a50f0500865d9825901ee00842c5839f012a4a6c872829f25920b0416d9193093622ac496890b0f06247204ac58f0c5a006c015809502e2455204ac58f00562ecc19280f70042162c23a8095053e4b2418086bb21f60b6c04b820c812b03dc90d8a2d012a1aec16d91cc8f0b0e1c12680f717bd0e1e46883870e0b152c4574387921e23441c389072366232a1c3c3871766218c55a892d121608e40e089130aaa039c3b187fd0a8a14fc48e8d3b12310e1e4318ab5070e039c48943879766218c2958387111a163c0158325120e11d612a835d02fe11d41a44387956a13b45d983870382242a276c3eb07de154c2aa8897160225721c3cbb3070e22346b3890b125a211408586d715750e1e1dc8329176608e42c780210b160fac1f787850e0a05cc0bc8a21053e2f145ea889111320e1c27682c1182b1b1c17e4bd5960624525e2c8a716062602510c88d07d60fbc90d86b909da2452474c4f124592346468886291bb2164527887491a3243c4688a2091b323644ca86e51331236636f86e11319234612788d125362e9a468ca4f156a0fac1f783af21522ecc88286d50d721bb446a88e511da237446888e111d2155407385dd1a761a141db81c7048e1fc43fc88030e0218c40b984ed11b12e9e2c783ef24652ce61238a029443243c51088af1672232a584c02b00360fbc5844b398b1e00ac1f78b3924720974025862d09952ce65d9891d12162ad45d38b3912592eee8e48920974f2e144c6848112c52e1623f848312cd2e0635b83dc96c70e945c24b5189e222121e7c687079d288651089209673468c8ba4a21925a0fb422a847b14422ce45d986d9115e08e448e85690fe6202455d890a967322bc299891c965f18f49e24b0982e2131a583c54508a92c1682292271e9127962e689e496070fac1f78b018302139a55dc3a523592ad62f383eb07da040c23c4a4f839e48ea510c3ed092a11524f6c3071505277e1af83d893b30e9c56749a3974e2b3a460c491088e1d5a062c3a501891ee61d691768b831a745aa446988d2502228fc1d5187510f611e852f1d890f3e299823d23d50c7e581831f16610dde28a8694863f1ee47da404991c6230418388d280330c7c02480191a222bb2024c019162a2c741838afc80330ddc18f841b00ce359c376851f087a027400a8017008a01241e783dd042e086c00c86c10d8e18e418083230732331a00cc41b063e0ddc376843d00ce359c04e8049008a0f3c17483dd0436086410b823507b20d3c00c80150a3e10642ba807507f619d425585c10b66102c1808b1d0b86324c0bb869d0dca13c467c922d13a21204592469d93b60c2458445c187d6164c20a86130c1e48c4a1144ab87d6103c9948bea879f170403383771ace10f404e804700320c7c20d82dd07520f3c1d486ed077a0fac25586c7278619d2255c3eb254e19d436986830d1e1a521e7c019002e1bb428f8d67077a0fac2c485b30816103c2db908b0da650240c6867d22220f3c25582328b830ddc21e86ed0832)) (q (ReplayFast.packedGroup 6 0x8f40e185090936039c29c851d114e222434286db0bc21444242907e8a7308f40e18903133223644cf83bb0bc21a141c384d50e3514261f5820d114a125c283c0970841136e23e897b09e2266428e88a2893721fc28e885483db07b44c081c508fa25ea0e2c3a70dd208f40e18ec50ad205643f99155101218840e2445b8dd208f47628d0120c907b637483b5047a070c2a883eb07de117419a81ed090a408c26a85070e02116c8e34485871611648e3445d874e24b20f6c3eb066a11847939227202d03ae0e183e107d626544bb8853132e1a1424283b504760e9c19a845d0e721e1c69b81eb03da143c230803902723c9c80b80eb0f2e1ec222ec3a70dba210c35043878aa2085439f88030fc60e1a22dc33507d60fbc22c845b08ba408c10a84d31005121634281c30aa2008448788fd0a3a0eec2f080f1113e05dc11b92230e7e1f8c28784d310061b644c6433587d60fb41f7902109a240a2164c02707d60fb41f78d1d278a139c5978b030c5e1ae436086c702e6088410c82290a5211e41648359066a1dec3bb8789090a22944c5896b0a9622fc11b81c32446240c01091af133d121601383eb07de34745978b03278a1ae427382190592121427a849b0943152c442449b960613d41f583ef09ce08a41f693c50d8e11e444b82210d8214a444e862f02e60d6419a87770f121dec11e81c324460f244444485804e03b49e2862f07d60fbc68e8b2f16061ae42738219059205cc1ac83350eee1e243bd822907da1b1c23c82210d8214a444f898512c6152c45d823703860f2491188fc81db4f1435c83eb07de03b427343c9804246bc37183a1241a252a1acc3eb07de2c0c5978d1d111e250427a854512710b261a784da858f0fbc31684c8858b1bac8a541c58d0a1b7434f405f8146175416387591929009e295805f0402009c015c02b00362f540b84027873e163c015802700360fb41f781c50b0e22bc19183250b561eb448c84850386154c0ac83eb07de0b241ac809710c608e416281eb0e6a0e2c38084d5079240e2242c3b50776008447a43c987d60fbc9138f3a87171f842a984d109b21aba1acc1c322d6435c4e0891d121e11ec374843c85930fac0d6836506c20a1421241c587de071416484d109090b261f592271e2507161f583ef1fd613447f4405f80be4552076c21921a5017e1cf852b0b1e00ac1f683ef0c42130c316892d09360c8c19287ad07162464342805f069e0d941af888d121e1b7412083c880bf24b41f783ed0f5a2464342837b165e2454428839f0a560f841f581c509a213542508359244e3c6c73b8ebd1e6e3bcc01e819501461754680888d0d461c8c0db8a9b1086423c379807504fa017c07682c886b30fac1f68ffd1d4e3cbc7c490351dba065401d815f17a244620e2c3ef07da1eb448c837b065219341cf81c5207e3e348008ee1032a44643af877f06b1071649686850a560fbc4909123244e210c78f8e7b1d821e1c0ca803d07e6143c3d081c51a89126e24d858f07de18b45978671122a14242688feb1e2a2b747f845098ce20fac7f48f1315ba3fba24dc3ef0936142426885391e223a4c76a8fe500762fec68081950e461f0c253857b25b514e624d85390d62489c75d46b1a44e2324787450987d63fa47898ed71fce14e42cf91852226340224dc3ef1fd612169138f1486a7089c36943158086167c3a98276861b18fc1a340ef8ea2043a006c35301de003435882b3055e4144801830d20a619ec987430d81de0b8c00680ef06a61ac415790030b1e1214316400d801a0fb4186902b05c603ba186c00d01de0d4c2c783ed061a41647079009062a3f4a186c509007a166c1fc859b001a0fbc1f690550c02142407783530f421e74395880721623b8c8409009189e189482b864d05660a12006c00d06a603bc00d827b061a1424051803d005648ac3d087190186077404d9126801b03bc16c835315520b8c1868509007a126c1fc80a301721e5c3d0908f0e32030c0068e831d8e1dcc767449b814600f41f083eb07de40c48128edb1ed6461409c826323790c3607783530b1e165c35882b3055e0c347ef901505c640cc18ac49b0c5905060a0837d062a1dc488c46b181de006c13d4661839a0e522f8d1730c491426077801b04f603bc28482e305ca3a92284c50901de0d4c15983eb083e026c157858f00560e7c2f8849b283244e4316912722a917c601583ef1d1a113c0709127098d14260778353055e3a6c17280ee890b121480e44db87b621b2242c49b1f8d0ece38887a307650b1607382c508eb244c55a88f4841b1bb487d41fd93b2268a0d4cd67121d03be0d480ef073e163c1f683ef041a18b42a3854b149e131c0fe816b08aa11ec496891d111a4d7448c420d87de47e2077c1a901de163c1f78475098a18b410688af244e24b448e8533209d11d61cf858f07de14fc2a284750c5a13240ac88af125a246448e86db14de439c44d44758a8a14fc295839f07da0fbc9139041209611d431088af125a246448e8507090911d61f7904b07da410432683530056006c82984c90c0205c44578919123a264404b850900762eec43141a981de06a4132d227203906a607781a9115e0fac1f683ef125a0e941d3890b0042243c3d688f512320eec1629215123a11d4913903b04ca412a23ac6db27e50b1607280f110c6) (q (ReplayFast.packedGroup 6 0x6c05c852b07d6113c20f842100ea025c04d828501aa02fc08e854b10b103566b3890f0a5611748fd885c817f03ac48a84ef03be063c18380bf028207ac42e40bf83be006c05f81eb01aa22aa05fc0eb122a13bc00d80bf117d077e07581de82831514075891510f213bc43f40ed9df6489c7d040bf8b1e07fc163402b8c16050200dc0ed01d6006c27780bf005622da05fc0ed003613bc32680eb017d008611081b48037008400d827b01d603b408581c503d7026c4f241df81da071648a84f1111904b69a183f281db151448e40e9873e0e9c28e890e8043008407483eb004f113420f40218a8a03b42a98027061e14ac1f583ed131a13bc27889991146152c29f9163133a22f44c4893d0db608f40e18685077205e40968421012e21f401082c917090086342823d09e213bc26781c523d60084487839f090a101a096c23d08f6125c246917510fa259c8d387f081d311342a280e904a623f40768027061e077c096809911c1077e0f585bf07d60fb443c830901ca108403a81df0902258c2398471044608a436386c3066a205c2f986d9132d0cd61f683ef0a5226140728309077607ac2a990e922060bcc160827d073a0d344a389390d1a18d440088e10b9a23620efc5f5103e1c7408d823903bd094e2a280e90b7e03b455a802112c60cd41ac825310f20c2c38f807513810d6644f84f3132a1734470425384a6440219ac335092e21e219ac47b00421b9c1da8ab512c607ac2df855307da0fbc122830b19fa039c2fc871f069e107440f8817032e1eec44f8d9923ca445426b84d921261c04340850b0a5226120f5c5dd0bbe258c55a88fc81d316fc0768027061e14ac27784f101d207ac344830786160c24010890f1112359c48141eb8dca13c427785530a560fac1f6885510fe458c2a5853f10ce220c42c8875077205e431a823d0d0a070c0f58871091a0b26239847101c6175c1c341eb8dca11f42ee81ea81d316fc07684f10a8a14ac1f582db092e108404b889701d207b611e814281db2454075cb2f160603ac2a280ed094213d40efc54b117503b62a588be81d70fac9e286c707da0fbc273822908f20884360852906b20ee43178b03165e14ac07680eb11b2077c4ca898b12d6267c4cc83cd0a9e1a1423e81eb90061fe45b941df846e0fac1f68479077213d41aa898512c626344cb8551038617743429333100203c43c483c911f903ae1f5889f114a227444b84ed114e1b8411e868501d6107c2df88a3028711f42ee8b7e81d711ec5b988a3252e1fc205fc58f0b1625fc27a80bf1131009e013870481d3152c5a888ba817f05ac163405b883e108404d8284804f1514013805b09de247202dc027005719340ee83ef00b600ac264405b8b1e18b2013c545059214ac1f683ef00b6009c4bb8973047a1eb44a289810d0e0e1436d83a527aa1e040ac883d22aa188434f402780b6009c07480bf07de03ac2688e7b244e3aaa075c3eb1d4e489c73b40bf87d60fb41f780bf01d6050c913903f09a240d20a1c3eb07da0fbc79b84d11e8103ae0f183eb01d613440a184c31d7a489c76e414389a20fac0a18f2f207a00ec54e414381460fac01e83f30f2e1e8c21985790b0644d49128f3e81d70fac1f780eb0986050c79d92272071050e05181e303be08f42a983ef09ae13640a186db03d600f491383f31ea21e5c89a87a31c3507ae05183ef1e663774826803b0d2e209c4c887450b061e8c22f843482870fbc0a18f33209a00ec2ce8629104d050e051855307c20fbc01e83f30f2e1e743d18807086610bc2bc85830b0a0ffc23086230de638940a140eb83c60fbc77092271d8102fe1f583ef066a028c05f803d07e61e5c3ce87a30f86201c219842f0af2160c2e885d301d6408c22c844d205d03ae11e85530a56134426984a91b8204e409f81eb1db21cd42618801204e1b6c31140bf87d60fbc05f40e98a7e261205fd01b09a2405a02dc2c9004e14ac1f583ed0386016c05f899512ee258c55a88fd077603ac28e890f047603a44c686e7060e07b41e5847b0716038c23941ed956a482447e40e9874e265a05fc05b03860b24013852b03da02fc4ae80e9074e2602074cab511f60fac1f680e910e650944bd847b13d903a68fd897a817f009c16481c300b607b423a849b08ba13c429583eb07da135407180e908b602fc541847b08e6225c2838870817f1ba411e81c30a560fac1f6830709b61f8405f8ec508f611cc4b340bf8a5602fa22dc3eb07de3a7c2688ea2817f070c01c80bf0e221c5438987a30e4e1ef4286848908b5136e3f8873516e6351c26d8a6e89ab135419a86e9076a08f40e1855107160f2c183873f0e021cdc3f88d4714de2dcc05184db807202fc5c5848889ab0fac1f784d509b2408a1c5c55107d60fbc3c88789042a0e2c26a9022893708f429580e5060a126c22e91fb1339126e1da8d370f22465a0f6c23d07d60fb4010890f03da13c420388a5120625ac16d82550776126c07284db07b61aec246847089b70d3c1ae927b1281101e28e80eb112d07b6487897f12ba1474075c2db091a0fac210841f0b9a452202dc1c30aa20b24013852b0b1e162c075823d03da008448784db090a25fc4c088fb0a3a1a1436d92a10776178407888990fe21ff483f87e10e0220043b1850f00b6169c30286370f4e101a242c4f109b6) (ReplayFast.packedGroup 6 0x24aa04ac095017e056c949826904d60adc10981a103fe08ec7ad8fb1065634143a28751021e106c7d9423b8426025405f815b034207fc949826904d60adc11d92271ed108ee081826d06560bb47c28d050e8a1d44087841b1f0d07fe081826904d609b413f8efc8343040c135826d28263e7a0adc92b02b6038436e834f02b602e412488ad047646bc0d0878b1012245c0ec89090d0e07fc48d80d91bde218448f8749122109fe77882ed1dcd09261d388ac8427040c137826b04da3dfc7c982ed1ec902fe05f890c812b025405f88d2812b084c05f810307760bac137826b04da23ac46782490dba02541ea885b1eb635c47bb8f9301ca09141f082ef06fe1e443c48215257605cc198862f069a2332124c8eb0746233a109c8eb017e09bc1368395039a084c46983a71151084e05f826f04da0e540e681d911a6236c45486dd0476068205fc09504de09b410980bf02060bac13480250705084e495821304920e0449d86d910ca040c458823902b6441405c81eb126d084e12482131256247c36c81030bbe443c430891b01ca091c24183d90dda042c13f8a2d111509fe197827e842724ac124810307760d9c1b4891f0bbe1b64430810b11160394319823f05b60cbc4848687076a084c35a88050ece1df4881837f20b50ed608185df01ca08fc18483bb1ae24cca197c103077609bc13681d9072e0e54197891685b721844958103076a22b41d2890903b2056c88282db0172371448d43b582060bac1378269004a09b405f838381c2331a1c0c26f04d60d6c1a3834506fb1ae410c83da865f1a040de855126650cb612792648493441446f810310b6238c4758309048e177c2418249119e0cb4454824f169a14ac29688db039e4d22196c687074a42aa124c483020609bc13680bf221645d44544103879a246c478826b04da4b24081419983022772081c8c70332092448f88f1020611ec95c85d710c20c2c50a8103073e11440ad4199923e1b94478810308f609a413592b90d8e49d4196886b125e091c0cc834f065e224c04d93c90576255c2df84170fca495c4a7432f820611ec47892b90d8e49d4497834f04da09ac17d8229079a09a40c783730b9a0aec03a8419271627741ff432d90c223c495c86bb2436247c123888b04da09ac47882fb04364ae435d90e3069e4a6c081826f0d86088c1ce86c724ea08a407185d70dca11ec134832d057601d420c84eb065e09fc945817712690cbe081847b079a24fc4be938a865b1b94081847b0b7e105c275810b04fe1f9449a427fa6321fd43bc87fd0fe2153c1dc863320b61d8c48483831001040e478832f02064ec41f7838108fe21ea081c8f102064ec44304103918e23c495c86c724ea040c482410d89d624d2081c8f1065e040c086890c833309ac13482b72526026c03a8893251a17344ab410da57209b413582fb04361aec13490e324364a6c1a7891f1116042c37284f5251a4c6403a87f5057620c40864103865e153c478810304d609b43748199076a0c2c1be91cb04fe4ae417d86c70bae038c93a832d12650df6478832f03320ed4185826f04da3e641be8f7a876b0e0447183b50746266a1dac0e7048e09a4135826d25720bec36385d70d86088c114927512760ed41a78351056e026c45043b58dd20ed43f790650f2214ac3dd846508c60fec21484eb0a4e25e44c3863502f21da20ccc8f1065e0664137826b04da4ae417d86c327ee25221c0c10312c9066637481030616066454191cb04fe250c0ec895f0a5a25b213fc30b0f1d0666081839f04fe250c0ad80b903310cbe1e6891a865b0ee4137826b04da0c2c37382451f323dec7af837f07020cb4197914687ff254444984f1129d0fbe1e688f102060fbc1f5c3eb10ed0fbe1e688f102060fb6241848112c10fae23e886e84ff09bc1368395072e088c361827e81ab091406a43e187461522081c1030bce09fa1e6c8f1257209ac13682fb04361aec86941a184d209b417480b903410f26070815a812b09a41368094850b0e5410b8b81072d07660ec828487571a9435386a2871708f42998bfe870f0c5c1ce43858dc22a821acc5b1055a450a19ad299088a4702187c6c70d7619d2183c63b0b790b6e456891b0a5e245a164c6ab1da10b1e5ce83a517690a16137826d0d260e72129c23b047221aa0ffc5330d41006e0c881951ca5003600d800c83d7120c92c40eb8dd203aa0efc499282907162e682bc837f166c31241a98dd64ef20a0c63f0695047636d856681d734d40df40e98486464205fc3ab0cc1016e21686f28037016c597810b0036016c58184f51119006e1f583ef00b6139c10c801b278a1ae42b8891c80b702fc02d80eb123902fe48a84ef021602fc02d80e903d622aa074c05b023a03a4496411d823a006c1f784c50c42131c0ac81410a5e070c69f87370fe608f44ce919d21fa11f444182db12dd0506297823d0db64e9208ec05b0282047437481a88283006c9ff411d80b6006c1f784c71232047429981eb11d904760ac862107da0fbc91d8521037a1a0469f873910861a7c49640eb87de006c262858f04ae46d431640bf817e016a06ac5dd12b502fe00d83ef02d6131a02dc1c500362c2400d8ba70a8e247200dc5450036077c05f80d5089e0fac02d40d583d6238205fc1df01d6245427780bf133207ac47240bf83be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c01d81e502121d343e287172509154609582f11a3648946fa42058aa208141588d43225108162a882b10022350c09582af0bd6087c11882e1025214ac1028c7524a21e6437b8c750b02337450f42058a56089c10f82050b0218a439e864d143d18a62ab85591af232940f281111396270c29689c48c47044465245eb845a1544157821f0562350c0d986bd07ba14ac113820700221b142ab855b0ab229242f58a0b073217de99284c68bd731c40c98dc68ba731a48838d948aa3174c41985508ba7350c2a8c52b0ab6156469e884c8a9f379c2a4d2271a1d150e2808c7f0322336229bc5cb090914160c9819518d9140e09581252362441a26cc03f25d5135e08b8d78880f022401643ed808644d21f5cd9d09a2365a1eacd0309fe342a1e5c0550fa50ece6878de71b3e387c18a8e0a82ef05dc0744333883a376a182c4cd19061312179c0bf17a50bc62ca85991a35097630086031bc24d1c6ca4253951629141d18a46848b136c2c14215802a0074058809d035e2f6a0ffc045174907662788bbc838f17541d989e681e319c441240bf95ae14c45e440039256000c08188610612247a001c86101e2000c08180e508ae02541cf891f121a177c36c824523a61e443c487930f0e43a4881884903b20eb44848687017e245c6f7891b090644aa05fc103077609bc1358551038e200410a80bf0c5e05cc1a6890483b302541d888ad06f6076442591e1122d03c6463810301ca07fc001809504d20ebc1d483d5123e22b448485df0db208e412e891b090603c20ffc48d000507ae6a0834c817f02fc40241e1a5ee00d43a2874d0e8e1d4438686f71bbe0ca41f6411b8a8a133208cd2271f9903c62468b8c8043092c8ef816b004100c629885d28007247c018847b07d6000c43788810206177c36c857503fe15d4137826d246a4e348cc88570d6e085c078839d10d1000e08185df000611ec184848112da1b6408c85751299046604a839f0a921e244b68119080e25a208cc26f04d609b49c691990d721adc10b8219069a0e7449993a3128500c6081891f04a60bc4018810d8dca1edc40b92728063247c0f582f112da094c123810306121b942a785df238636640188b4d1406140c28283fb02060c242ef83bb04de09ac3b285f7248a207c31784d7244605cc199834d021900c6178891f03d6094c08186e50062207c9394031820625b412380e506121c7408c811b00621b943fc85691616153c1dd91c31b32028c17984d9042a078429b8da30fd90bce07283090bbe49cc40b90e922060bcc69087c721990bc644081eb90c2094c48f8305048e1b9408181eb01ca0c242ef85f7103e1c7408d8031102e43a43dd8b4d0a6602541cf926d14060bc404a88b5075e2532182c103123e0c242ef8095073e44aa129c103123e177c04a839f10c20c24182825322562542129c3050206218448f830904a6177c04a839f04a244ac459430584a60c1404a83af11710c1612992371159094e182886081e3070408180f10aaa02541cf826f04d6094c43583cb0f221e2491190e9257605cc179862f06660d3443243ed8b8e4b740404305923e0c141f68543242a25822a1c92b0aaa08e408180e50bbe1b642a189091236097634381c107be48e412e835b1116042c1da89048a87485446f43ed860a07741d88094860b21840ee809507520c12178d24d1f6a0bc42f58d210f6a1ebc38787a5262213c48664305820622b411c892b012a0e7c1d8890d03b20c1448b853124850fae1f683ea896712cc0b384c680df150c067843b08a901ae037806a8c1717242424607892e1432302c4b1098917e626a82048beb14e410245f38496453c10145dd84fa16e42d881248203040401645d3838646a485e91ae8ba3120c123919e8b5712049b044a9827212a22d3c58d0b6216bc2c9c07300590e461c883b083772b7c5238ae503762ba208ec6850a5a20043f8811c8b1f16c4135845e8b1700cc67145858b6646e20b4c4b50c26055a006c00d02d1031e00680c68b0700349254579801a1daa289c00d0a2515c6006868e8917003424541d7801a075a2b3c00d22c1154e00686068a7300349334529801a4aa2288c00d2441066e006819a871300341c4450f801a4f42286c00d24d5142e00692548a1300348bd40f5801a03d20bec00d02f9141e006927e89db003461544db801a44ca26ac00d1f71034e00680d2810f003404344d3801a422a250c00d2139126e006907a8933003483c4489801a41f2016c00d00591216006859284af095c93743ab874e46bc91f83aa88f32de40854475981a2b944158bec88cb44bc05b446382ee1ba4474445f801a4f0a05ec03d017a0fe222ec03f0c06264222dc53b107d0d4e2928310844b08941a9443584de09ac6394381847a0e02197c355065d07f61e281fc886703e4460442f8106260a16dc59105b509fe2c8827e880f1bac901438783a20e1a1ffc6ed13bd0fbe2cd922a87c31ba460843d5800635f21e6c0031c290f2600682eb0206459a02cc55100b10ed61dc933287070e9439d43818db62b6a1bfc59127dd0cc62c493fc865f13d49cb42ef869e2fd216dc6431c6509fe32190ac84930404676423b97324dba109c5910ce218b20ffc10303fe0c14184895283ff27a408141a181f21d5a0adc16b21fd02fe1998214812b02fc04a83c90492) (ReplayFast.packedGroup 6 0x6fe00284c1190617f418180ab085209dc34683e30f3a1e8440383051a66196c0df468d996e17c632d859b0be10c1638c80051906162436480cb0d7a130433c83fb0886108418283eb8566173a182c68d186217aa181c0ab26aa379c7168d5f195a0fbc3d084430e32385c6188d84800b09dc065852b098e03bc2a7852b098e131413b8005019603bc181826b0b6208b436483050692184c24243058a56131c2628277000a032c077830320da0d641828d0b19f633bc6308c8f006e2aaa182c69f060a365463a8c8f032e015c01a931b0f910c160218c950f2e1e843e1870f191e2b246344303819608b4364834b1a723384698906d192a349c3cb87c3191d03be11686bd043e1b2487a92630b9a0acc1a581b921c629da002c52b098a131c1fd80cb045a1b2413e834b20da001486680ef0d460fac6f0832b021e1d543cf8c9507c6342c1728ca881df14ac26384c501961b24116827d069641b46f38d9f06560c0c1f880ef0f2d0c0e6f380cb0d9208b41a5852b098e1b3411886bd043e167c68782d921ea438c5f9830311e63612002c52b098a131c37a8797000a379c64a83e31a1e0b9465640058dea1e5c3d386fb01961b24116827d069641b41fd830507d636546ce83f107e615ec00284a6860b1eac381832b021d09de0658231045a087c113850104ee1a3c6c886a51a560c141028db2860b032c3528d2b04ee0c146d584c11b76166c1f887970f421bd438c86ab1b6235346d793550156353c64e8c311ad91aae0658dab060a13046dd859b07e21e5c3a886c90d7a19e413b86a51a5601741138231045a087c28085570ab610740dc8c6d152e481c98f83091ad91a96065868f1b2208b4364834904ee0c146d582270462087c28086bd06b231b401b83f30f2e1e843e1874f191e36cc26086791b76456c153882719e51a3e18280cb045a14ac2ad86c90ab209bc99284c520da184c1a585b1090909de18280cb0a5608b42ad86c90ab215746d69169069609dc6c88623a64a41b42624277819636ac6d68591083631b420b8db10b5e43e4029844b1b5e00dc1f987970f860c1413b8db3098236ec2cd93171ad90c16065852b0ab615642ae884d003e0c146d685438b5e1052182c0cb1b5608b466487950f421c3c3cb86f50a56131c9a386c90692156c2ac884d004601042ae8305083a0d646d883111a56353426bc44b1b5d0c160658227046208b410f85010a0a4c44636420589a21a8c97692d481af08c4116821f044e150a065c0cb04fa081406b42f1808e05c206bc0cb0a561334182855b0aba45a466982ab22b617f406b82f10c9a135a06bc0cb0ab615748b4852b099a334c155862302d6035c8ac85dc8c47032c2ad855d22d214ac26684c50296012c0d685dd88a21082178c5dd0c461774065852b099a0c142fe92f31a36166c1f8879d100e189c34c82f119ed188e2958cfb099a17fe4198d4285e3032c29585dd099a4bcc2ff82e705e117fe065852b099a4bcc68d859b07e21e8438c8ceb0c460b9c16e868f1916339420e803d25fe044463045dd8bfe032c13586d10d8a1af42ee8611090917fe065827d0a561314102c1250ce20aac8ad413183ca17fa065c0cb0d4a1934098812b0b0208143558cfb0153165c05446ab8256160426c876e8d4f14b455f41e18b3201540f046a58262032c68a852b143d1a169a3834c87ab14ac2ad85590aba2134011843e8767010464b8160826314ac09880cb0ce2287a098c0cb040a1304098844b07aa03c41d943d5840a032c33884c10c4604c4225845107aa114436682310d7a155c10f82e706020f749138ddb1af215845be43d58aae156468783d51a0e1a142b08ab114622a9c0d68c61022e33aa351c4d121991a8600f8c328d3f489c6f04267a44e379a098c6230d1e10742c880cb0ab613041028559088604c467f8c8b1a160f546878c6119d613440888a26826316441338d090262489c6eb80a3194904c606584c101e2489c098468f8b2214ac2ac855d0622108400a801d056a31522c8c52b0ab215742d7841721f200741884267a44e3742098cd311bae36546f0805d04cd04262ab855b14b1032e2958231043e44a40848497025e04c40658085098a0c142c885788c4708c410f934089af489c6fa8ca507eb00ec4c843ed82260fd2084d1290212081429586cd046215642ae830109ae0ad420e8047035a0274182801d0b1217f418885cf0c9a188c6c78ceb07da35e2311c6bd043e1a3c4ea44d789ae081434f84510d1a1a8402b86231a3633ec645859b2601188e314859d244a188c83746a198c2489c63a469f89ae0fec21046978aae15749b5468f85ce0f72346caad19d648946bc46858aae15642ae8a35187d135e10284d71c0633fc6e8859d2449135e08482050b5e106c20b90f900a619843428cfb18ea376c2ce84d720dd1a1608482050b36489c2d784171a0e106c63090f900a64c5c67546618c52346a31bcdd726aa355a314d2271be9154630086030c6e342a178c52b0cc2346a084c20502560bc429585510c520424330ccfb1916001c0ac8839099618de9a38cee821348940848ca48c5308142a8812b05e218a46758d790c5f322402187a10e9e209a314c0010256081422882f10b020b7c22586290bde17144058811211e1e7c1f88d570ee6375a314cddb0bd7489c68341098256)) (q (ReplayFast.packedGroup 6 0xe2e8d1838a878f087c1188129045a1b24326867103660f2c1d787b906de0f1c1a685fd06490f2e116821f036608c43668301025209c42ab855b0a9a1b242ac855d09924d1c25d834d0bfa0f2c4fc89f513ee27ec4f789bb13c628044d384f1077218d411e85e10db604721e5c3cb07aa0444656932f196e32940c9934487ab31d489a8c84879735e489a8d8e865709a42ff822d0d7a156c10f86c90ab20f740d9837906de19c4195834c84d3087c118827b009a04a400985ff04d21b3435e85b123d2425416a83dd090a17f4116821f03660de433883c78c9a2bb46c78cc3137e35e2195d32509910c566ca813b1a6104fe863803518b504ee1558de280fb31847c8879d0fb61e8438787970f861bd401b818f18b6313430080050a9a20340b080572262129c20184f900fa195409d813f01ce11fc12391950ad10c162618a32860704ac6338d791b0a01542cb90a721e2162a170c22d043e06cc11686c90ce218b41ba858923d909de4d889af09de26d20f3ca330d9a08c410f8e2305620b5462e82e103ce42546608c87198604a417681111399081e00991fe83cf1b341188cbf19960a9c2d882d504f64254009829c82c3342c268880c8197001426182d6810333cc9138daa800b02040028d430256032c0b08cf315ba36aa0b0c005010209dc6a1812b0362153a0aecbad175e14b45da408182ba00140958a3301020654295855b0ab2081c6878de7109a494402081350f421cac0b081e705c6371a103c081000a28cc0ae8195025616649128de682bb0014519812b019614ac2ad85591b56165c426813502ba4894679415d85c6032c002812b1b5649443d0872b0082397c6d340818196081c0408005025605742cc803f0dfe36aa0aec20701961b24116800502ba049413e834b010228cc00384c120da32746d58db31b220c5426b4207800a04ac040827704ce06c632f810a82bb0014095808102ba1b2406586bd0cee1664912830482bb001409580810b32032c6d5862f1b75020604081b118ea001418180111a8606c4065852b045a1b241e5812504fa0d2c10380b903ca00e40ae87230ea20cac20c83d508a90cae0028125019636ac6a1852b0ab615646e8810f065617dc6ca4207819600141e5812504fa0c0c0088d43036214ac36682310d7a087c1138dab194a0b841ed82071b7e35e418081e715720f1c04d8a46879700140d8812b01961af436486771b560c169878df4860733ec0d8c30300820014008812b0b2e06c41f8415d82ba04d409b81391472509c6ce4303800a04ac2cb83f90f321bdc1818d4307960c141f392470a56131c9a38d9e87cf00146a180cb0a56156c2ac85f71b210c160028011060a04aa1e5c0051a8614ac09284cc86070014095859707f206c60658cf30f321bdc002812b0362491c68741b1819633cc3cc86f7000a04ac2c081251a36196489b4081800a06c4008808119f600dc1814081800a04ac1e58581006a166418183e700aa02043878813211a099a1f3c743024a015c9578df48607001409583cb0b02140c883873d25561e8432c83028797001409580cb1b56441c01b92ab0f42420c6ad4303a1062bba13bc00501961ffa0d8c159036209dc9a380050256032c1818dab1b220c162cb9170860705640d88277268e00cc03a800502560c0c385870f0e4e1e846b185d2860700cc0408c27079509de065800527da36cc2818de0836300140ac80cb093a4fb409281b1255636aa0d8c0050256056403a849d27da049402a803301021c1c3a88de9036213fc13b93550a06355c1768d7884ef00140658daf0a06375a0d8c0cb045a0014092827d043e05640d88559057a296a05fc0bf0a6614b456a427184e2010401b8c5c84e3333c0198c7481df342c9868cba800b032c116855b0d92157413b800506060c148b4841b037e0d2c02983e704e2130407783eb085215240218c950f2e04cc2c88c7d18d20c4c63245919a4a153a2a4cde718ea065c01a808088531c1c38781330f4232543a18d951bc20c4e195831284e30c142c8841b000a09dc13882e507d7343c67d880d0eba3182138c305037e014c20d827704e219849138de7265a31d21f3c52b0ab615643114305800a374418182770196489c0778cfe8607001413b852b0ab615644268135003e06fc6e88cd1060a37f20dfc55b0aba150a002c277019614ac116855b043e1b242ac8005268e0d240df81b5109a04d400f830307d6333c6ca819514e60cac698835907ce31d467d8db91b86309a1f5c3030ab614ac2ac81bf109a04d4002934704ee0fac1828cc487d70c0c2ad852b0ab206fc426801f026a032c10f822d036a1b240029347069209dc913830519760f9c65f832b14e6065c7118c5c87cf16c41f34305832a010451443038ab614ac2ac81bf109a04d46f38cd9076607940f38cad1b8e0b842a741bf800a130464185fd037e379c716859b07e21e7440386270d32371c1718548837f001464185fd0b121b2406586bd098219e413b8303037e0fac2f892271a3506fe0df83fb0bb906fe18181bf000a320c2fe84c104ee14ac22a868d083a0f8c01e87a10e1e2b24642865b22690c0e00286c901961af4260867904ee4b646fa41bf800a1b2406586bd098219e4116934706920fec13b8557060606fc6ca8df50cb6110c2108ddb06b21584698832b17cd) (ReplayFast.packedGroup 6 0xca055c05717c20154019800505ae02ac20e80ca8157063c019812b00b628cc00381ad036236bc0558c9c80b700d42cb858118f2494202bc0330ab6016c01986bd0d92015c33e80d7883a2f8402a800505ae032e2238e0480fb019415691e880af2f8402a855b00ae2eac1b48b1880af156c53d82430ab22efc1a78033000a1b343628231044e0f1437490650ad20e7c3f887b70fc249348fb8b69173e0c041cc82a9266d015602a80330aae156c085805b16f1015623080330ab6015402b805b81362c6202bc0350066001416b86bd0aae156c2a686c9178229ec2a5824315a62f1c0e191750ffa1e4c3b18b9300ae19f4711841d0bd5015e2ad834f06be46bc5d540558ab615645df405389062cfa01ac0351bcd0136002844105ad00d602685570aba2ee402680351bea0974019800505ae1af42ab86c90ab2014c6ed841d083204ac33a8dd10b2a195c4c78055187e10ac2208dd680a7013401a8df504ba00cc00282d70d7a155c2ac80570e863744131849f00ce06fc2d0881b0256165432b89930c4a30fc41187410856014a02ac3e50c4a208c41487410fba0ff427b404d806a00cc00282d70d7a1b240268675083610746e88ddb00b601542ad855d14f213c45db405b8066155c2ae809700ae1a5c83a89f4809b00cc026841b083a37446ed805701ae2f8202bc00505ae015622c8053888e375a026c0351bea4b840954035800a0b5c116821f009a00d426181b4806b01340c7800505ae12f46f080331c1e06b467d8ccf027200fc6dc87270e9601540198de7009a06b46678e0f19f6063c00282d7097a378409c8db90e461f0c01f8261006a32940558dd707d2156c2ae841b1ba213442528bb700a6016a026c035194a02ac6eb800505ae12f46f080330aae156c2ae8de7009a015c20d841d019637446ed84d108b2076460b40578ab6155c019807d1bce383c67d800505ae130c667812b0b02015a026c00505ae01f42618ccf0ce2013203ec07d1bcd032e01a8ca50156375c00282d7097a3784019855b0aba106c20e8dd118f6376a03ec035194a02ac6eb800505ae12f46f080330d7a156c364855d1882042c33e841b1ba213445db8459066500d600282d7097a3784019855b0986379c66780350196013420d86711ba236ac268807c819700d46f38c41021501f60ca8a7a80af2de426c4035800a0b5c25e8de10986333c09c8039006a0fa4019822d043e063c0da815f1c1e1c8c3938cfb0f861d2c13086f300a601563fd812a80a7014c6f3800505ae12f46f0803308363744647805d06290136095858100661af4364864d0cfa13647078cfa806b028c0508636806701f4019826700aa00d40198197244e37d401992270b3a4abc62c80570e8500d601992271bce001416b84bd00aa00cc01a80cb244e37840268ccf0e161c9c680404d95862b243a14033809a001416b80331976130c0268c611a1e015468d85510cb604a2019c04d18c2343c00282d702b200cc25e93470322346a019c04d18c20154687819719f600cc0ac8d0b01de04e48c0875d0e4615ec0b08d1e878f15444df4081800a0b5c8c08e13097a4d1c70e81e71b35015602a804d0a9d015602a807d98ea01349138c6080ab0154040807d009a001416b822d0aae156c10f810b16f206cc26186608657070c21e430389de2c6203ec0550102042c32b812b0ab6155c5bc822d043e06cc03e859d031e3164195830316310cae15592271a610c0e02a80810aae3284085407d800a0b5c25f8159009a04fc03e8cfa84e311342104193884216bc2e7419199de32ec67d819303cd04fe00282d71a1612fc65d40818c9a0204338813f006a18a42ce922704ba4b3a09fc04d1a361544094caaf19f5020602686bd0d9219d43b781930101042601a92ea8103001416b84bd0256020467d8d0b0ede165c8c040d789de042a040c12b024a04fc97b40558102013606b86c9009a1af402a827081af013406b855b0aae04a41138231045a087c5bc850081af06440268109060643d406b4303832204a45284109809a015409481910d921af433c810884e319e40854191809a1af410f90e302520154026822d0d7a1b2433c810b14ee24a41a582a7025504a6026822d043e06e202ac00505ae12f402684c300aa31b462e8c7518fa2a7c63f4055800a0b5c2618271097a0134118822d043e089c02a8db31b56140466485052669015600282d7098609c425e805519ae378470f81291586309c6c541298e1e1a2a02ac00505ae130c138804d043e08b40da8129032201543ae8cd901ae04e46354191809a087c116800505ae130c0da8271025206441f4800505ae336406b865d02720fdc02b815f0afa15ec2bb87230dea1f0c3798447080a12a42168e0a8323087c116800505ae130c0da81290ab615740cb8a9f197e45a466884d114f504a600282d70986333c6f381911a021c9438487d715861d0c6209130809b08b42ab855b043e17fc02682b1054604ac00880010b0204a40208597060619440d98c7f16f22492094c2e5009a35e463a82310d9a0a8c18082b10002087c0948ca50222278c1768652809b013400291bf05ad0b860958581226d09a609b83b283cf166c8b8404d84f6004c02680170bfe1b34118826906020cac1cf81e7078e0f2c41282e087970f1c116821f0d9206cc264868506e9))) (q (q (ReplayFast.packedGroup 6 0x153e01181048a9b1b041c7834c8a9312a402c45218d820e3c1a4401f803a007a26bc0ff09ad143673c92271d5114163488484803f004c00f450392ea1914242450186aa2e5227ccb9b06aa2a1227bc40f0b79113e5ee844f1815137e22684cc866f1fd43bc810b150a0cdc5cd418d8c3e04ac256818c89b30f0c0e190ee89af141c0d944d5a1de10920abc15f02ad12a63238643090909de7178276833f07c40cf44a783ae149a081c2eb0206179422f830e894b19a433780588947055c1e4442f885e18b2250c1111cf9127e4d389f7191a27ea243ca811786348c5e7446180b20e7409c864a889f0d545494441815a0412101c24b040510f66378d5116e2372a218c3d707b2086c390442d938e284451b8381147d10ae13e80830272121200fc01f0acd10a62b084870e5e0fca18ec31d0909101657c8d288807133c866440184b204ba1fed3e90a150fde2b8843e87db126485b43eb82164fc453243e999b64ada1eac3d50e990f9e0eb852487cb0874117812e87b715c429043d580721ca438b929087972fa463187d4878f2eac53d835117250f1601d8df0866717a409c403388be00ca193d0df087d0c5609c8322862715c401a4305a176476499242e183aa00b216bcf4903ca39e2133c12b0059098e7ff81951dbd09861e0817f00a9097624593ae80db13bc27a8aa280d301b40348054846711f44d84037806e0fb20c1d2a3030612ea118c81d222643ca116c0470345089e02a85390345087e31e867c842b19240c590c919d200b407a81d500a901ae58892c502150006000806a83ff00045d241d9800207fa0e1c0010b0906fe0008214836300042fc41a380024c0a006c0010019031e00080c6833f0004193419180021e6a0b0c0011c0d057e00087cc829f0004341413f800236d209ec001034504e60008616826700048c5412b8002053a094c00109a904960008bd8821f00048c640ef800216e206bc0012111032e00090f68157000425040818002427a02dc0012135016600086d280ab0004119404d849a143201ac0010f9a4b42019c5290cf1004600081ef2605001e2ca86f90c4900162c48615069a300c8f8400180aa00cc000804d000e106c01a8011007a001416b844700b233fc687813f1a060fcc26880a308b21e5c37a87a3080215fc2184059806600040268e23000d0136026800508a60b5a02bd0bf1a9901360008033190e01546458e231a850006000879500690006019804d00ae19340008e2300b1000602b804d0f321bdc3cb813300aa004401a812b0b02165c2e285ef19d6004409585ef0c9a00cc00282d700b60abc1528d8f1ada000425e88251b020c4c6b4405b8aba155c00885ef08f608c410f805b167e17ec2d5405b8aba004423d80330462156c241847d167a275c27780971aa6295c598835709bd015e3cc86f7006a0b8402680110066155c2ae805700b20acc5ab8b4308fa2d6a02cc7a10e561e5c37a8055006a01040ac800505ae346c25e8d0b01de063c6878033083633fc2ab855b14b21a8c1568ce080af01343d0872b00aa00d4020800505ae015c68d84bd0ce2342c6878d0119e5015e7118032809b00cc02c8e2300b21e6437b8057009a1e5c02a86f5002200cc00282d70aba111c68184591a9a33841568b1680b301543cc86f700ae013401a859b002204ac09e8ceb0f2e1e8c008800505ae111c6bd845916ee0b646a54057806a166c0088033093e019c0df85a1025617142e385ef0cae3612026cc51006a18843ce88070f421e5c09980411bfa2dbc6fd93471b2e180c0f38059156226fa008c011006a00cc118822d043e089c70b8419083a37f409585810b2e013470f8057230249443cb87990ea21bdc5b7812500b6343c7078501226e0d540874057800a0b5c003844f1959013601980111c2e10740958c53006a01d400282d70aae156c2ac849d097a12fc9a38e2d19b2367c0209251009a180c3cb87a10f3a26fc099872b100e196402c8cb1103a4a340ba8237185e4f9c0cf4055a44e00d2026c035000a0b5c25e93471c5a079c6cf40118066004420e8055009a13447098055009a00d400282d7097a12fc9a38e1d1b36335430181e709e626fa008c00505ae0044227805507f6107a008c055009a134400282d7002228cc00384bf1951004601a8055009a13440088081025649443ce880700ae02ac68d8657078d02ae01a84a324a10206095800505ae12f402d8d0a802304ac02a804d09a200d4019800505ae004492887a10f321cac37b8081097a049470792471b65020601a8011008204ac35e86c90cea4b8471393471b4a04dc5fe815e80af001416b8ca9097a4d1c65b92c71931015600282d700ae01546fc844f194d015602a812b006a165c019841900b6341c00880811afe065400c82af1b61015e02a812b0fa600d42cb8033007a0fe43cc86f7248e016c02b84191b62383c68340578256016c02b8cfe80b72b7401a405782561f4c01a8597007a0fe43cc86f7248e36b4707803280ab00cc20d8df9083a00ca026c03317c2015402680d707f6001416b841f088204ac01a800505ae015c09290cd0dea1e5c928830480af04ac35e85570ab61b2433a8e110cae30e2026cbe100aa155c2ad80570156032c0268a59025600d401992271a060044157805b032a36ba026c3fb0196013420f40cb81ae) (ReplayFast.packedGroup 6 0x19404684dd04d647342c7920d0a120b745568135063606fc33c426b8b62019413590c508ca198422f84b7865e0dfa09cd3e1239a142416681390ce609fa1e2c41f05a309ac6b990970bfd05560a582f0814f46ec01f815500320f1420f808d05a21ac414093e10b9e16b431684eb046212dc1ba80a705ba1992275d3e106f212bc1a5936885a30b4420f43c5a2b6194c0aad1bb007e041c0aa8f071f8e3a347e98c9513fe0f120aac155083600fc168d3e10b9e2f9452c4155807e055450e841f27c20b4420080f32326019c9f0808d04df09bc52c44b7a5460cbe0a489aa84df0964083821506ea199497482dd0d72418c32c862d05de239a10ac21504de2b2a168c37914b2396c83188410c5a3e847ac8fad05de145496f4155883e0194135803f20ee35cc2dd808d2326425c689837904e605543ef802d0cc20b4485d40579faa3c1c7e38fcf1fa63d8402b8c94807f2c1c8dd86770032107c001832f0b92117c19791bb0cee006420f85c908aa1aa401f928908e32c7425b89ce807f000c242864d007d08ce4d98233135900fe2fe805308e200fc9138991209111c675f8f4d137e3cc2197d1bb0cee006420f8691000601d435884550b9e142c354915b0b5a11c437090b509d608a434b832f0b551b8635886df8c5a294a36ec6b10c5a046a362c691246a0bc233bcb07171a19dc20f80030d8a172422f8677083e000c36286cd8c1617f432683f48d8b4f5c23880528d531a442a582f08cef2e3433b8067013a011c017800300a6102c242845f0c9a0cc40c84677971a014c204867683232ab436640438d52064201fc043007d15261e08548865f014c19786c48a2b010c28a46d9a766294a36bceff26f63efa369c41b0c811b466c6809c807f00ec01f8e6e8d9b117491383f91e1a4c4c77c461788ba489c30b83f48d931b0435b86748d671acc97c46c596522d549468a5e8d7b4f8495a90fa846303d420041e39f6e3a347e38f9b1fc23b3c0f182308d6b42fc6e646b38d664d4a358c5890b9d12c625883da86a3295c59283511661012634680488c0b14fc30284848d5f172432680030d570fd42fe84848c7b178431e85848d3f0b3c01643f587ea39c47868b751dfd0fd69138e8907ea3f3232cc65914d11a7634f8fba8b87413c9138f5285df0bbc5028fad0cae3eba197c5c30d3a0cbc4e8830915fd10b64e3842d074a284234fce911da6078c34f46a5a1b24544242469f9f963e747f182311da51a6682192271e8d16ae5868b5a80a74d8c5a093630b56014a34bc4db060100e674480391d99145601e8e7087e3146c28a8454837f489c1f88f0d1a5e3be209bca87026e489c2cc8e891d9a3f240f281be826f39c475c8eff1e12079409b4511895214422e2c5c51f251a4600b91448d1f35cc2dd823a8c2f3c343018ef88bdb17b47aa45dd8eda421c69041258bba07c4092409f8abe027a09fc07d027d05de278817688cb03cc23244dd8d1a1212120c24109b9150635c86168463010411840058c3a0012086c483021912ce2a084b2858700f41614583a572160a269c68d09a515ee36f857a8d1b4ec4001468b8126022c04c8003005903be13e80ee895712ac4ee44dd8bbe2082121c24309b91a165f190b48d07165c98246498c9243221eac3a50f190ece12591b6871309bc1c441bf826e3bfc74483d5120104de91383b3026e3be2053c0a7244e06fa0fdc44707ee0d4a0fac1fb03ea07622eec2f1028e049218ed0b9052a4f02181c015227907460e8831c814f3e3c8208f6f2076029c82141bf9dee17747a3413d82160c0c58d40ad815a06fa058c0ad016204f2163c1fd058e2b3a22cd03b2086407422c90408cf33f0c7df8fb11f8211660fe845915c519de52c8a1c88bb3f347ca8eff08ba3b322fbd3310bed16565e98baf074e2b5a1a2c59504d60d12330c02d01ea119232ecf1d244e3ffa288d3d90a210b5616a940e889f2254227431d812a0c7232cca59275e13a4208935a8cab054402a45d9804607542ec46538032107a328c18124ae1b2c0c8464b83a20e52323c369076118f636e87d88c6f1b749a5883a863b0c741cc463582d218b2317cd29057518a624484e88c4f02c4169462580523062311c4c70256213209cc3e5225e04e230dc1fd1659140e281805887030e941c0461784d61b0425480d6864f0c9c242426584ca3caa112c2251df918561218662844b489c7d841cf839e0892303c53f2221089611281cd0d2908561e082148c03093430340ef810603ba2ffc5bb15f2450a2fdc0950412082c02385388bf3088405b849a862b0e6c0e88315072d17de1e0849b005a01540a8834c8be3066c02a45eb94ba2cd41a88b268b0b161459a45e1969e298c2788b58832306445f2848489ef191427b405b80b604ac26441d78166075c21f45dd9dd63cf40538f428bab13d43f440a78baa029c22c8cf11a99174e1298a4c8b8b3ef465e8eca8b73010475c459589520d220abc4a9240104e609c81568b2312a41a6413f84aa0ef486b9115027d162e86c8c190c35161652a84f116651606348860a8aff4344264457d94da2e0c5c4457b8dc21b5c62345778a0a0e7209fc5b1027d15c626684c50296012a189c31300b1027e04f85330a5a2bca2aec6c70d7619e20aac1552171156e2d78be48ab31a441ce45578a5219d22a8c14f0c59)) (q (ReplayFast.packedGroup 6 0x1724223845f00920136266804d0341015e9f085cf22b64f5c2ad8bf9095e2a4422391e2804b02d40f68eb3010a4f840838005007e46ec02b8447004a106c2e489dd00f6117c4438a1c817b111c0a08f071d9e3a347e38fdd0b3e079405e800f026105062e4888708bd01ee9f08005098a4f0403d82d0804b107c33d8c77004a45a40a082d0804b12ac012927d087d07b605a8107000a00fc05380579f523e84742803d23763bec64a87a10f3a1c643f5805725fe3dd202bd353088e13f47d585610a6a07a402b40b583da001410a80032376115c05a841b251201f411880a70b92117c8dd8457016a106c944807d04621abc05342319f423bec7d18f590d6a325210ac03f03da111c21b8691083e019c204809d008e21320f6c1ed007e111c02986c50ada1bac36e41eda376001401f841f0032111c029856d0dd6029c07640b580324a244ea4005800a0ef401f80b503da096420080f3042a00649f0912f1bee08c420f4215807e00140f680b50dda09641ee840101e60ef410a435187524be2135d3e9029d08569f0912f1bee02140838215046319c42e492ef087e032c29f851b098908568dd864d083e31dc21f927d05ba344c2d081fd1dfe3f2c7448a4b1ef107f628a922725063c2a0f6c005016a15d40f68019007e09ac07b841f0ce230220f6d1bb000a02d40298691000619340fe8671083603dc0f6900f0c1507f602981fd016b00141ba80b5042a00fc04683bd27c244bc12c8df7080203cc8c98653050201f4118843f0502180416a858706a1085605a8019000a00fc1d5821501ee111ca0143c5875e0cb21d5c653016909ae002803f00a6111c2b940b586ea00141de803f016a0a0420d826b225e4f84046919304b21004118807d1bee03cc21f82d502920d4695185ce85ab14fc93b426b800a0dd485a86b10d22085407b86de842b1a44181800505020ef401f843f03c60bc4354824f065a06c60f881b083c71ac43168c08837f03e42004125939e2c742418b1a81ef1a441de804705e202741278061024a11dc35d916e816b0dd400280b5083e15d420480c794b23f1c8dd8a1a816b15d4029919304b21004079841f011a02149f08107007e35cc10a8d130b1a16dc95191bb005a0c5c97c8658800b0de41b7863f007e03dc20d800527c2021404684350169001607b841b06de42d41bc86711c46193401f8003060606fc06392890c161a441818003000a07b207bc65301ed06fe00c830313aa4a2406340f786a24f841bc80f706de10d413580f706a20de4187864106de18fc36493e1086a0234042803f087200b4897877506521934197834d1ae606fc30b82d5241e1a740f1861b0b8903de1bc83511d6603da1a8c03f06f20c0c06381fd800607f4135c41f0816117a0fed1bb0c9a0c3c90f841f0d22019c04e804703d9031e02986eb0ada14ec21f40b586a2023404293e1225e172433886731c4618fc1e081fd01e602d4063860b04d601f419c91cd0d860e741d882e88713106c1bc867106061a444ea9289087e182c0208c0886a3190494490cf0a1e01f4016833386360d32135c3c125920ccc1a641fd8b9218fc016843f07ee182c25c8d0c800b011c354849b000a13120f6c0390db20642020ce9905e100e601c8041007a39b20dfc36f06f24f8421a808d083e019c01f86c9088e44bc1e081a10eea031c079857906a506860aa84c482772c841c08ab6827341249138f4c826b4dac83a89f508fa27ea097cb19163629442318b1481ef2c6c58b847d1639029e5288b1506ae042a02bc2dd1f3d00fe02b87bf007d015e01f813501ee029c22a852b0dda09641ee83af0b7e015c00c9425156e2c5c58e81ed163503de07b8057009204d401f8019284a029c042808d06a204d401f8057003203dc2df942517f22a2422a854b11fe11542958b1702862c7207bc057009204d4711803f00ca01f42d880f7090a04bc046824d02724314174866124220ec209cc139007e04d403e80f7025e093402b8e23003250948e682dd05961164913861b1e5504e601f81350b62023402b8049090a01949f080a70032277422f8139218a1574232813b06fd04e603e80f7025e093411a85b1011a0124242835900ca16fc00c942507ca473416082cd059604e422a827f02b214ac1a780cb0d0206840fe863c83432a540d0859508e906860a18a8f09e22fda09ac65300af04d40d08e23037e015c0d080a7007e023404293e1037e2774a128135110e09ac1a8c3fd0a164b24166802d0c5612da135c03f27c2029c0df89dd110e068405383510cce09aa1a8c135007e2fe40d080a70b9206fca1283e504d619b4055426b8342029c2e48e230c9a1aaa0e1c5fd07e906fe20d81a1826a029c32681a11f8e3a347b092e51fbd068620f91bb08aa029c01f93e1034210cc07c840b061e32cc200836f086a117a0d0c455007e029c03381a1026a0f9404681bf1a2609ac37690fb03860ea4303426b834206fc689845528562fe4295810704d60dbc33d86210b0a17845c682d11f5a3e8474283ab0d050b4665a835108fa17aa135c58d0b124f841a6826b0cc20ba418b804d076109ae16e838917de331a0dfc45527c22fac25e867b061e19d45fc86ed06de10d467486490d3e19820d0c6c7034231da09ac03f078a01f407b812f049a0d6419491930b62388c16880a7284a) (q (ReplayFast.packedGroup 6 0x1402281230d220c0c02e86b1083609745294085826a2e3202dc005008a035c02d808503fe0044002804500ba035c02d808503fe0c0c358841b099a132428b825d0975021604280d281af088c08f81d880bb017406c80048017002c103405d800a114402e40c782162c441aa8a50817b0c142634061864a4fa40b0405d800a01143684025947e311c23f8c2c803f04945c6400f829a1952005c04503de07dc0ff4005800a107400f8005004a003c00580190dda32ac0308121024e021402e8b3680c30094007869121520bc200fc005092e00941de800f008e000c181869122b20274178806300c2093c65790a9075e01541ba86b90d7617dc00f90f50179028e36586bf0cf9009601280a281870c1426540c1962604ec58d40bd998e0e4c174408d950a290c4988a74801f001424b800f000a1074348800300160064046867b224a32cc31580a319561bb406b821f21c6113418382170a262132051caed00150236002804d889a500a007c005092a002c2388005001600641818691083a023400791bb0146113405e800308be168465594270c9a040c2b3802f009a17b42e192eb1d8639f479a8f1703ca09a205ec00313aa0dbc081845f016b0a5418340a38c5619bc973800b003242d44ee836f043208a41ee82dd0d5a134c238408d800a002c1ba8379001e006485a92150c420d3c23d810b16362c6430a8a5080fb113450f400b800a002c24b830280f73d747ca82051f8901761ba836f077a1bb41ee822d033e096c260922880af2c540758b1a804b125c002400b800a125c001869100160ef4012804722b20bc404e824f00c60184094813303e207cc89c83dd0d721bb41ba834d269e42ec262404d9636012658c84f114a100960248005083a1a44226800f284e46ec0124049800a106485a800b083a32ac90a80c6807f11e450e4029a05a0ec2005c005083210740018495001600a40239159007e32cc33d8041860e117a01fc0050832027403189dd08f601d41a7812e8053002c32680052376106420e8003007200a433d862b090a16840fe86d71f9500a6002841906de002c2268443083a1a44001802909be18fc85a884d08be18ac8ec8307064a1b0c9bf834c805300141b7844d2376107419c8025807204da007c4df0009002e0028495089a110c8dd841906f2029c7d48fa51f423a147d183e301461e5c3d086f50e32002c8ac8f5908062962005cfa10a2a3a147d58e011d910016024803f00160d3c002912f080206fc59b92e901e61adc2238353280632bc0aa400580160d3c01f91bb0092001400183030d22111c0128caf001e489c821826314a1003e7a38ebf032a0b5c520400b807e46ec01480190092001400581072326111c0078fff1a2e01f4026400f809200fc20080f3037e10fc22d844723760104024919300fa041c0148019000a00fc02690371e623aa48218f6d0076003c1768f8b06a21af41068a58809b489c73c8f391e8e3ba401e83f30f2e1e8437a87190d4603047a281dd05ae055475f4041809200fc2239193020e46ec0028041208e3cc475490450b32083c37e81e91f160d4480c4041888e464c08391bb244e3d2c73c8f490b2e00f41fc87a10e32030497f81e91dea0d44794400ba376001432e804d0016012402b8575237600a400c8005208640dc7988ea91eda00ec00782eb08e1003e02e85a90a321ea42ce84cf209219c452c400b8092015c1818003237600a400c83bd000a00fc005800f244e3ce475f8ee91e8e1e543cb86f51b9a1a8c22b8f45087e0ff41f880cb03c5003e348830300520064024803f01ee0bc421f84470789002e02480570d220c0c00191bb00520064002803f251210fc22384fd0082489c73c8f391d7e3ba47a38f49007a0b5c3ca87970f421e7437a872b0e321fac86680c30a6a003c0054041808e0104122405786b20d7c8ad4049a37601ec053803f0052015c57680490169015e03d8029000a0064053864d00ae3cc47a58e791e72165c96b803d15a1015e9139047206e3aa42cc805680f7001432e80050052013401f808d00f502d62e48130811b01242e48131071101ee1bc865c80af168c493404d8ca600a68dd8005171900961de82f1049e06c489c400580ae0094002803f005206fc0018691195e0bc422394030dda00ce2e480328053015c0128005007e00a459b828122fe111c02640578ca600940028057037e000c03d841b011a1bb42e490e3043611dc22f855c811b009402b807b0d6206fc20d86910606000c1de85cf0a1611dc111821b045204a42ad86de80f7107c0338025007e015c2368401013a011c3488409086e309202bc025077a001401f8029225e2cdc974825908021adc08780f300ae0a04046843f01ea0b542bc853f06a5015e0128029000a46ec20080f3225e0ef412c810f007e464c3328351166e4f840838575011a107c6b9826f14d100a6012857500a5009605a8025000a00a400c80490c82107c28586bb0bc600cc3584029807e46ec05a802501f24f848eb83e5225e37dc126849308ae041c00280570282111c03d85c9017a0bc4014845e80f703e48eb841f08162874443807a828319ec2ae86d280af029c7d48fa10a2a111c2148faa804b009405a80570032107c05385c9009200fc098c44700f7117c0264057804a006420f8e23009202d4002803f00ae) (ReplayFast.packedGroup 6 0x73c2a580651c7a12cc859834c80bb03d4174836f0762462407a800102120de497381ab04be18fc0f0805105d2109c02e82290a9a016c226866f09990176174863f067a017402a8693031617e42238622826746fc26641098002014407a836f06f20a4c0818295062a42540c284d4800303d417481ab06f204248c480f506f207841b7863f25ce06ac09983ad03f207c43248427084a110c00084ed188a02dc2c482291aba0d32099c9d506de18fc0ac825f026608a41a68587084e11a4212413386de18fc1d8833d11fe0e7c1a7805500ba062c3498505084e10942058b1b08f60fec1f08133063e05dc524433d84420e341a641e182060bf2084c10902ce05bc18a829282134cdc1d882930206425405a822303c103d607a810906da070a084c0f502120b8c0d5911d040647d490c875b031e09ec009801707160dc417f80fb13aa0cf4a138395058e0dda19ec4c9067a43441638f931d963ec40f38fbc87170d940e1d1bf280504260d5810903860aea1c4c8250afd070e212867f0b7631140bfce610909042617480f523ea48640d5817f06ca070c4ea842709be193422f85a103fa3f2c72881091dfd0cf626486c9241505fe8fa911d0eb61bc41b8817f221a0ec41c480fb0a9a0e7419e805b80b6109a1c4c37106720e74361909505250786364839c81eb06ac07a414985fa134c17d86c70d860f240a489588387109483b82fd09a60bec35d86c3277613620d5d429000503d60b2816d02d603d40d5836d21ea0ba41d8831506da05b40b280f513aa43d43268427084a35cc221844d184247640e1845f0b4207f47e58e511eba078477f41c3898a070c25d4315820609861e49094835705940b5826106c206ac1c482e305461bc40c78427084a1134610846707160efc9848355062a131430c84ba87170b1c533837687130aec1becd290849075e78492271f9106ae0b2816d02d606ac1e18b9901f60f24151828b01020ba428381d70a3e0ec2130c6f102d606940d5837121ea0ba41d88261052615342a4909916761092149cd73084909860b2816d01f60f24149826103aa141a07ac0f524310dde7ad8e4f25563ec207dc2fb043608a407d84d68667134c17d822906660f2202dc05b08490d5688d862c86a70ef41df82c686a311f42418a12816b117c1b785bb01690d1e723833ba44e398a18fc56916560c7a131c26316422c6c2998ab6864b41b486884c6862740cc39e901c81ab14cc2988c3d180a307c06a8a3086072be483b41b380a206ca0adc54b02b50b5e76f92271d7d027e241809e806f166c01b42d183c60d32132c08300124aac9138c5e820315ec36d86e5189503be077805881fb03f4080405b88ce0162015c2650056489c02d41b3833606ca0f5c1eb06e103be07785e8853718641bb42879cea489c74e426f816e1222134c02d0a72110c05b4241975e2e545b58a7f04822f3a050d019244e3ca201bc0a1006d05362e785af0299098e7969227203d01e603c8a2e8303060427486b904c5034e0698bae84c71b04363850284bb2f3c56c8bd707162e8a12cc125163a2c6c4e78afd0bbe2ce2015cf4f1dee3d0c0158f1684a714fc34284a9264a0d32126c03d261508c6092813d0d31087e7ab922720a508561ac9077083d033606685f2842331bc6b78111193d083e7cf8e5902223a52106ce5d02223a72102c4a923e507fe004922719cd033606d80cd093244fa0face81244e3ac20f9ce6502223ab20f7c9db136e27841c089d283db18cc2ea41e593d627ca0f1c2290bf1076e20785050a0507660858baf06ae29fa0dfc16703de000401641b1848e08f44d0419f8a6230fa0c8c5330d4d062606f805082c3059c2844151816e066c2c9410f84a6174c54c83a11519011641a804480372e44087801a829b125421041419e32489c7f940438302140c02186c704222cea099cb4b157a04cc5a3413b843a08ac0dc413784364692099c6e5065504c65b08e4280373ea400d8ece825f13fc2ee412d9c720a1c7d3412989520d2a093c5b11565048e272837d09cd04862548346823f04b427d410f832e065472040eba16a03aa083c5af084103e60858b1b09ea294207bcd99168903ce18284c481d741dc8ab89dc817702ec14c8d73053606245f240e7a1a2131206bc1510735003e007832481a72e841d18bd2819316041cb4045808a2fc41d28c1280cb19bc0a7806480534a940144025804a032451d84811851032623e8483144902e633a815f0c1502962f4815e813b2b8c41a809d0ba613cc575409d874e2a92032c6950949018e09a806500c62cac0738ba880632b5c5e48baf00622f4a032c13500c6473c5d785d11761018e4f98b2b13f50176591833b071a015202dcfed209641040158f8e808b20d457440118bce50aa005d097109d001600280d90016001402286a10139002e00580050172011413d80a48017001400580d90005002e02e800b0022172422f4011801645fc02e400b800a01140058123013a032400284530999002e00280d9000a035c02281ff0022017420d800b000a011404e806313ba01940ff869101ae1724326805b083a133426481f50a2e12ec99281db089218e4239827b01a603ac4ea85e90dda0c4a075c005008a0b2c8c340d388ba064491385b8819307dc103405b81920c0a005c005008a016c091809d0016))))) (q (q (q (ReplayFast.packedGroup 6 0x27bc4d389fb1402278c4fc8631077208dc2ef811c83872b5c4dd848315b1016e02d80950002070c376836921520f7410d8427091a11342128557060618ac34b847105922ada060c259176603020e1c05b0385089e26984b5031508265668a43270e2b5a0c5c3c905f503a608583a504ba15ec03987cf0f9620543f8856316d649cc4fd4073a38247f4539405b80e60254000805b07fe1bb485483dd040e086410d8557214618ac255869700932c6c024825880b701cc8df809500020dd4074869b02e6081c1ba818b00b506f61d581d68317430c8ec40e980e60dd404a80e902e7062c0e990ae81d301cc1ba90f505d246fc00080e902e642a412786bb03c24a040b0417386ea081c02dc173084a311426285bb00b503a619680e882e7081c8be8c4481d3042c5bc80c080e746fc0ac809500020ef41a7835b06d203a416c92f3009e0e8c854824f065a255483582090daa49c417d8227037a072c124807306220fec8e2841108f60ed4310810b16f205cc5e08a7f13f608fc852417382e60d04123866317850ed6262849d02162de4243834116d629fc5d089fb172a2f4c07285df0d0e08fc1da434182e62c7c3f887f70f6e20541a043a381d2013c0008369012a081c0b88023074618b48be860d0b1631121d1c0e9237e0c7a074c2bb00020d6c0748bb306f905ce4fb8c8d134d03a615d827d05d20b04000836906b646fc0ac8095077a0d3c1f886210c5a13048be83f7084a109c33f8c4508860e8c23d906307b60bdc0b985510daa042c074840107a9100e1438225041b083408892271c890f5656b83a717a60bcc1ea440189ea02321c9c1d70726399c9138e4a81d303a41fcc2f30b8503a6074808c833f067c62443f1a37e109c15d8095091a0fc21fbc0952152093c0b3816f03c241c41f9c28b00590f6e1ed8523051a189a1f8c425098a0f148b4423d847a15aa1f2ca59084a13141e2c4e303a50eae5af8b570a662b121d3cb8f14ea4e1c5d043a5978e2e7c5e0838115a50e8e1ad862e87433b949138f5c872b3de49138eee872704441c6ce7f1d6e2b74757438b940227ec4dd8b6313e10d1e7eb8eb5022239aa1a0cd9924e62d9a19fc4ef09ea29aa12cc47104b10ce64f789a7270e27ea199d0ef06010c7e26684c50296449a18ac4f3106d098e375855683c3082489d86268307044c7284001a6ae000202dc589264a060a000d42904c61aec36786c30d8e016c000842682072e340f083468003098c08182630002113416c82f705760b2c36381eb21762094262426384c6109a170c0f503d20c52131c2e100020b041a7826306250c5630d8ac1158e47640c84313963a2c544e7921715f9098e170800105be0b6416e82cb06260c04111821b089a0824163826286271094170800104da123418142e180020b6415d826d084a19fc2dd82e11a52308c3f342e180020b6415d84250b7619fc13e808304da0b3414482e108be11343f393a7090905860b7816085c31bc41b985510a0e137a000ccf500010b465be89a513524e1c47942a3a44e3efa08cc1191e1909a634784d30b1208ea0f0c1110a1903d673892271d1102d67818fc31d163dec02f8fd0800350a4000401782e2052c22684c480030004171801727b6000405a801705c603d40d5804f25e6130c0b3895520d604cc3158485084e10942098268826720940e740b5802e4c1c00b80b5000203d40d5834f02b24bcc0b381330c9a1b242ab86d50a961314171906b084e11ec22191e703a612ec2fe8177054607847e58aaf1fc50a8e71b8e5116ea395a0f0c1e10b4a3d745578f6283c31cf40038fcc82ef2df44d28177106d074e8a884ad090904ce00b816700024bcc17180f503560dcc2a584a920d613141a690bb2782187498491510975005e05a800105c603d40d5834f04be04cc0e981e10c9a005c1b1845f05460b1c9848427084a103c22683250c962132151c5a1051e2df44d28427084a103c1f0847b106e13c41899294851f00e4108400986a6002200bc64d04be074c4ea836f04f6117c01c80170b4208441639309084e1094611844d109908467dd92831f61078650f882506f20dcc22384a904f20a8c16841d3809e4bcc995820702e2130c0118145028e0e5416381cf0012068c22f81050bc6019421b81d28013020c0048d6f042210f20e7c59106e504ce09980f50002013c0b8814b237e131207fc2fb044608a425140b581ea00040d580ff039e078408182a3016903fe00080ff0265073e1bc837304f20a8c0a4cc15066503fe02792f305fa0bec0a486c70bca08a407f84c109d2311202ec67f054100060d58001057601740e7828f0a96133422f82938b761092147c54b2805073e02e805100020aec17481ab039e0d8c323837d051a0c549088484839f03d402e805100020aec17481ab039e0df419c828f05220ec4242857724220b820e7d37d0575017600082bb00ba0d8c0e7816702de0c541be41cf8002017417480f503560ec41b182bb06fa081c1b182bb02060a3484a845f044608a4364839d21a22fac622405d85d2000415d827d010603d40d586f106e60cfc1a08291051201740fc816702de07c4100805501fa03bc2f4842f0213131430c848480bb0ba41d886f10356141402d4001821203d4174800106f206ac02e83ad06de18fc9738425260e117c315866f0b66) (ReplayFast.packedGroup 6 0x16e000805b056220cc8bf85cf0b5e061a02dc0350002016c8bf915b0b9e4f5c35885af0262057c8af8421030e09c423d844302da059426285830976476412e808e82bf016c001837502e629640f9805b139d023e8b68cc70d6e023a098c3af01e20ba2062c9fb140226ec1c089f080b700042e5803506ce000c1a7805b0842073c242405b806a03141d783d105ba0004155836706b60ef41a7805b0262105c08181b280b7105c2e585bf1c560f340c18a1d034a000c242823b00ee053c0af8605098a14ac02d40c58002172c01a836700060d3c24280c50842073e807844d2806056423c81ce83b715f40ed833f14e1073e0f9849f0215031601a800106ce03140e781318366079407a81130261079608b81151c6a489c71d41e1834a11e20e7c4170206073a0edc57d17062e1a0e7c3670367042c4fd84f5134d03160008417006a0aac17480f103e603140c140f1a152093c2a586bb12aa0c040f040c586ce0d6c2df834f018a500c295810b13f627bc0f689a6818b105c1e682e90b960aac1b3835b0b7e0d3c10380c5036603c426184550d6610dc204811d00b506ce0018605023a016c0d2c4090269047605f8a0080b7016c08e810a80b7016c4d040c58006121416085bf176648c416680c5082a14ac83184ad08aa08840fd418784e21332062ca230af60094216823300b60314506847d141d0526282833d06320e72079d3db058d01fe11380fe80a30d4450b4035a31201fc01a8001000606940c380f305c60b7407d81ff0b9205f430583b12422160406585e9091a10841c2840d08de147c016850700a103ce0d2800300fe00d41b280010ce219342e4814910660b642648039223a434410180c9090a0b1c2fe80f28293000433886cc806b50a401a82e3029100d6000803506de01fc3358671030e073c419827b005e076c001864d0c1617f419881b301e5076e000827b0026275491886850a8609c483441cf830e00d4000807f034a19c4112800306de19ac2e4860b03660c649e091f9058d06ce1a682210366083416341b38b020e620d2c03515d9061e001800100fe00d4338814905b209ec00991e9173241a418182708293000c03f8001006a182c2fe86710c9a04f657683f481e73ef489a8fb080ff00d4000917f00fd02d617081d680ff000401a85cf0b5e1084221844d0b5a4f5c8ad82810de201fc32880f303d501fe1bc803580020aac158807f05ba00d433882130c5a1bc4a1480b5031e03ec0be826504d60ec4246911f0842075488e840d0a0d02d6338862d0c1e45f4378821301e20aac0e7837304420864114818703ca152427682fb23ba17a201ad42900021734001807f05ba00041588035016a04f41d981f123bd04f61258447040206ca05ac03506c2063c00082ab056201fc16e81490de2000c1a783b1016a133426281a521a20efc2e584850aee057c0ea85e90492141a05ac3bf06f61bc400185bf088e113405a807702ea076c21040b5955a0e5407a80b5027a3b9477f92ab1c8505d65be89a911e620dc21083fb02e900d600082ab056201fc16e81490de2000c1b983c1095207941d6854b099a13140fc816f21762b2c1a6822903c6126c21c843b07fa00d20f2c00309520ec419e81e5071e0c64285854883cb000c2e585768293000c07d82fd09a60dcc0a4909900a205bc1d8407fa85200042e6800103ca01fc0ad832880ff01fc00081e501e21bc4158809505560d040c7862d22fa183c30682650156053c246807708420ddc1c282c708aa0e64261911c80ff01fc0ad807f00020794194c0f1055602540e7820d8a9641aa03fc00105620ba415582cb058201fc0c782c7050e0ddc106838a80ff000415882e9059a0aac16583c303ca03c437880950b961214308814f058e073c1b990af0806061c24d832904ee0044017807e83cb07940ad81e500020aac1b980950952172c2a5906b069a4f0426241e5866e1bc400082b105d202542e5848503ca0cb422a842125f60b241c2c46b0bd10cb604a85cb090a1bc424683fd14ce0cb20f2c00105620d0419b85bf0a56111c226810b14ce2e3450e8225026a16540f28ca30d1213bc5e14341866e000415882ab06e61a1419cca67007d0cde00082b105d20b0416582c708060e2a196c1ff0593057c26241ab9c5213320c1cf731e8e39a4304904280ff060c9138f6f207601fc73241839dd63cf403f8e4882f310842c5823a82eb18cc277817909c211141c2413da44e060c37e405b939227140f689bc8003000490a805a81ef03dc5ae405ba85200040ba836706ba0dac02d81ab075e0f441d482dd05ce0b8c1de8425084e41dc0f7844d01f6119c2a884c502be12142db813c83df07cc0f74175a8524fac000817500b60ebc1d4825d873e070212cc1f3139d070655b8b1b16420f3c58940c181f203020bad3eb00b60b8c15d800106d20d6c1d783a905ce109c13e848d089a08f408582090af60e9c19c8239076e070412c8a7f172a05d45e7425989ea2a142998392847b042c12e82090af60e9c1db81c1067208e411e8a7f172a05d65e98bb90c6605d43438555269908f611e8381066d07ce50e81f3244e1284724405ba852016a11fc17527e5016e67a805b02b6000402d916d0d7228b428e8259012a04f611f813c84b328b4060423fa2be1cca11bc54b21fd04762bd89f713fa)) (q (ReplayFast.packedGroup 6 0xebc0d040438002004420f844d08a2110c0d6800501160aa48408159092a11ec04b800300ea0d3c17482c1008618b4022917d0c1e183480784b101e20ef402c82f10daa074423c83f9231e0232021c001035a00fc0d0824f0bf500fe00081ad000a0aa400883730de212a42a485bd0211001e5338a870742169408c80070c063e5c77c925f1f2900964d48315134900460008097000600942d986cf0d861aec363801100a2448402193c1007d014600080110136009420c86bb035a000c2d98485066200fc22f80011c1e306c118403f8002026c00c81ad031e009418791bb00a22872008c0250d8e000400282a900221f44312806e8023000c01285b3090a000400282af0d76019c00880810c564e3403b803e8103009400080670022001435d830f00ee4e3400282af007d01be049868b059a062a012c001012e000405c8025035a01bc1b6836501020db400c91bb1802000c22f840b00a7014c5c64081803246ec039c64d099a132422990d10c2d01be0008025034e06b405c8003012201bc316917d143e183439984471a261d5c111863501f901be0008025013600640d6818f23762874028806f06ba0e22037c001004a026c0c781ad0032000c8dd8a1d00a243b40d3837100cb132412984cc80a301440858657023101467e58ed31fc6079c7ce402580e601bc337938d017201cc037802500020014157836306d2000c1fd8075069e117c207840b010a26944798b7d101e20da012c001000a0abc310809306d20aa41a783c324620bf418085830596129416e82df0436019434088d7096623fc163822501420a1c01281150c6e014450c406f80020014039836306d2193415482af0172000c1fd8075069e098c0378081099a1324229849d21a20f1404e8616810348c417e830105960b7493080c280df01cc00182630a521b249618001000a024c1b1836905520abc05c80670196020403780d90b0e43448fc406f8126019c2c4840b01ca152c0b384c50d1601bc25d40e584be0bc42a781a281b3019c2428d130c3e12fc2bc928702a9032e001826324620bf416582dd02c2030e1638135014101ce061862d0c1a45f4000800505520abc05c8003069e024c02283bd0aea0d6c2a886d5019603dc0398a1f0a7e039c0858a3d01b20392039c07500e503de07081308197160c3128332808b18b43078373008a1bc42a440c38002001415780b90006030c065857506b603dc26484cd0a9614fc1e2803f021615ec23c8a3d01cb17b434c85ef03862db44fe8b97179e2f2c1dd80e5047d03de000800501960d6c05c857501860abc03a834f00e70564039408189ee121483184ad0442086411484c50a960202039c07301cf2e340f08a1c80e7042c51e80d907f617b434c819d0bde04d439684090f9601cc5e140d9836613d44dc40cb8186000400282af00060dcc065811b02e60ce2065c0b901860dcc0008005055e000c0b984a90672024c91a919904320262061c001000a024c15482af0172000c91882fd0602160c16e832f01860dcc2ba8a610d72032c2648bcd0191032e17e82cd2462000c03385790c52032623c81350d31030e180822919d24a8c19940b98832000202ac3b1077e015204ec9a516fa090c41b409986e6161c60140978132025c002409587a21bc2047c26b0c59015602a839100b101e62478564806b134c908818a800300041288034800300d40ef8000808b12548cc87c1043204ca000c03515e2000c01a80010b7e0d3c0a682ab0562172c04782df05ce4414229845101a2037c225848504ae10842b6856f0172016c1fd86d50d6e1aec10b821b012a0e6c3ab8225171a28740878ae7008a0274279848100f1023e01a9215000200d40a685cb0556000c04782dd092a12142a282570ada1ae41d8814906e502e617e818b04761b1c3124095934a26a419a8836811f000401a814d0b960ac4155800305d2121424a808f04ae11542b6856f0d6e1aec10b821b06024be49fc8398811f151401a404b8916495a01ac03501b200d4070804a80c307dc0df404b806a0004025806106d60d9c2e78451020d0186025803505ce025416f82e500020184338866b06da17241b2845308a2034406f848502f2275411282c701ce0322030c001006a11440c9803501be0344228845300020b9416f804b05ce02541a785cb06c2121404a85bf0842016c11d8175171a28740eb82250ac21652025c0350002012c33884530ae1012e01a82e7012a000422980d101be112c025917f22b6173c1ba849b2546161c0b980c2809700d4000844b01be034422982e7012a0b7c17285cb090a025402d94030096161c0a5802b88f200aa02dc48b0b1500d6a148035077a00042df805b0ce219cc1af836900c220cc16c82e320d213241ee852b21a208d4142829b0196175c4e78b1d1636120c5bf406182be000402d8673006a0ef433590a906d20d7c3388d6700061724305808f0172403c8318185095a104420483fb082e086411484c507ba14ac1cf82dd07520bec030818d0d02014c5c68a510b824e6c8f58b5d161e043407b40b9806a016c6b3800106d219cc85483bd0cd619c42e480030c0a057c2df825900062c6c2f0824703222c742418b7f0bae02e4262844d0205057e02d803506d2273a0a1c9b3135a06c40a140a5889a123405284c4811f0a7c83b8207030d) (ReplayFast.packedGroup 6 0x15c40378015008a000c03883bd00c101c6067800300e20dcc1e08061819e037426681ab00c21a2c2104071800613340d580cd0d16108403882b680ff0684266406f80020054022806f00fe15d41ec83d70d6e085c17482c108aa000c26681ab098a032c17880e9073211e4715838a80ff01bc0008045002a1154001807f0ada15bc35c86b7042e08640d584c501d20d241cc8a7702130b1c0a0407f80de00040228015099a06ac1788421021a0784071406f85d2011400a845520d6000489c804521fe005400181ab098a05bc074807f00dd03a630e84850b96109c20f868b078a10ec99240e38272042c32d865c8197074c1e28219045208ac835822d0841005e0658af715f614b457a401588a20ba40008495091a11ec0228003002e00540499327057e0adc2e5841704fa16d424280e3195e0f641eb86b90d6e085c10c84c5201e18741cc834908f208f2071c6f10591005e000804501c632bc00b40e388a20ba40008495091a011400186f100de29dc071906b002f005c266406f800603b453381ab00aa01bc15b40e3895204a41a482910b6a10aa039c2a7229a109a022c04508a61134223852b0006000416c827901c615d465783d907ae03dc07e86b90d6e085c10c821b073602dc084810b026a01cc2e58e23090a10842c583fb08f203a2084c107186e0a9c21340e38a8a011413c82d90002114c22684470006042c0718a67212e021409a900b00e606cc711812c81c70bbc71182a7021200da022c04500020f5c10c83d90d72111c22680f70aea000c06481d309d101162a2845305d2000400180450a9611e40b98a77002303b40088140808b00042268003008a0144071410d9c56281c25740e38d32038c257410994ee041e0f18128808b011425741038b96108c2dd82ba81fb0f6466f83d681ef0f641eb86bb256503d64ea805281e30884114826e81cf3e7c7428fab03d201ea072c4a90139038e2278a0909060f2a06dc1350cb9036621b809e81af00ec066c16f02ce00b204fc2f3013e0472065c19f0a6614bc62140c38646035c19040b9822e045471f404594ce0112023ca77010a12a4148809d0bd210aa022c10b03b2281c0238045048e177c2418a02815b0fac9b2830926cd00de7d08e851eea39347d780371f4d028613e8291051a0b4204ec1e30691026674b92271ce502562c4864327c50236125808d22a6036c1f64047808e042a046c24b019a454c0e48091080d015e5768056810b029c0288a768103026c8dd407f868a29da03dcf751d0a3ebc7d0824d07dd01ce2ed807311dd01d68ad86b109a5015e05380f900ad01ce32d865f20bd019e0c9842680cb14141cd405180a23a8436086c70a91018e11d8d2880b3076c54b876504ed015616683f280a3438414482cd05b20adc1a580930935011e5b2835714c901165d88357150100fe20784e48077072c05b403991ee00b2018ce5502263a3a013c2970a1100060008097000e000c00082b5000a106c013804b06d6485420e8e230461009e0038001056a009c338917e804f000400382b5000a06b4013836515da388c03940278006000400382b5000a069c0d6837122b60192008c2c70596299a003c0110002009c0188007000a06b41b58050800f001c01880011c1e1aec01390a9012e00441a782a90136024c1b4862d007200ec9f4848d083d00ee412809300fe01bc16e83dd042e086431a40398c5a403c35d938d22fa18842618171028e437c20f847b091a17a45d9847902160fe41d280c5048e198a018c001002200e400080070062004401d4031800200440188039808a0012018c00100220aa4037841f089a06aa013c0070d9e1b0c3638001012e000c008803f008e383c0138005035a06bc044809124ae107c2268451091a110c2fa93e9098e00c417483b1060a2c8c2ec839d02a600b2018c003015a110413340278002026c0138e0f000e00fc023809700220d3c20f847b089a1254228848d0bd216848be864d06c60c940188a67150e07f401c92eb1dfd00c632681590982096c0218a1d006207f403d404396fa0f840bb40278002009c02a8043000901560008011000e00fc01dc2af083e0c3c228848d00ee17a45568a1d0232168407a8a870cae07f42e38eff102600ec97e404785522b8201fc0070002025c001801109b600fc0d6841f089a445c023405180fa107a023c001007e0044022c41f089a010e0d684cc807f001c00080970006136c2f286c7004e010c308845f000a0aa40378093007e131a013c011004d010e0008005055201bc01180930116001c04b800309b6326c1bf831b06e500fe0a28167013100c61518f00800f000404b8003002201d41a7841f08f6113424a8451091a001c021807d0cde19a40228005034e06bc044809106d60d942fa8047029e121418384c70532127401f8509212a0b54071803115da0f84031815d239e0472023c3c3045e0d4c4ea80551add0116008841f000e010c03e86690002025c00182a90b7a117a021c0070022137c20f403fa57e0a6417a812b0a11001e0088001012e000c0d68005055200fc183845f0002025c00881ad000a0aa401f836306d2193420f844d0116420402384c5035643442848006807f0004008841f089a06b400282a9091a125404b800300860b7404a82fd007e023c1de8044807f00040d68003007e))) (q (q (ReplayFast.packedGroup 6 0x15842468fa6804f017415e401381160332008c04f0006081c14182a107ce162c01782b30022019472783771f3e065c7db40118026009c01c803d26ca4d9c24182f3002100be01780651f3e3eec7438fb71eb6197c9728fb080cb02b4032402f802600bc01c936526ce00f42418a7f0a02042a01ec4791fa900e67d3809f1f5500be056882f1d36404c8019015201607a41614013888611e400980ad1fba3f1c7ed8e8d1efa3f4c01e81c680273a6c801803d0225003e0048001000e000c00984910b9a18ac22f91250036022c0078093057202ec1488451089a0ba49ed832521960e641638a670449003e00480010026000c003845f0036022c29481a90b42173489280a3006618ac248864d05b20b9413c93db04be2aa4017830d0a22041c01c80af001d00be0618397058e299c147401b8b9a0a4c0e24013801200040038621000618b48be88250c22183c00d940300fa14ac22385450a96114c174806f005e05cc1a2822104320e641eb82c711fe004c112402f80f2022c34582a1059e0ae4017841b01ee048c0644079856e34a4210401b800e20948be862d0012000400182d905ca09e488d93db002a500c03e852b088e151401783d701ee085c10c821b02d2418c05b884f0d1616fc00d402f858e29dc5338f9e80370f5c07b821920c6009c00d8a7f028604b43449364804f20bc49180c4802b0b6c09080e50166477415282a7080a110c211401380f226945be883709e214f2005c63f0139002600a801300120004003800b000605ac0b2816d005e18ac22f84db004e0912017d2b10c5a20943078157108e01ac084400b802a001c00081b701220224958801300060234005862b058a117c01984db0c16493c28482c702f606d410d80e70b76107c23d81c0801718b48be917f280601f47308447001500560028013001200040038003005e130400a84910c56136c24280330c16493c21293510826046c0b092cb0211005600280130002001c8bf8067002a109423d848d04e610c402b402f800a004c0008007000600bc248862b090a00cc30580c70dd6493c21393db08f60b1c0e0402f8026002400080070c5a20943078847005e029c0a08237058d01be01181d105a5004e00380010012004c95889d500de18ac001808101e6121431d85c908a20b14659841f0b76014a040c0070002002400992b113aa01bc315800305d2033c29480330c16457c162815b0d761afc04080890162014c2dd92bd083e458c221844d0179014e2de840b0832014a040d2b1036e109c2618443016a0892037c62d104a025403580ec802700140038003002603cc0374013800e004c26080090002000c040845f006600fc37580488103001400a80f904b1004e00280070006004c04080f38c561214063c5c919e90206009800708a6287a009c0050002004c24889d500362942009c00905d20b0400080070c5a209404a80c701020c4a004c00700020b648dd82e521ea06dc00480fd021a09ec00980f30006117a086c0a706aa4f6c1638aed1f3d03ce2c484d3052a428a004c00704f643d417291bb05b200040018009090a184c04a911b0102275496580f31f3d0206248802f995e443c0604009805e000c2c485a122fa4f6c32685290922182c004811d196602044ea8427084a097c221844d08d2188c10891d9058d037e2e5828d057103467ef810f1e0d02ee29b82b90b76107a05cc2b9083a0ada04ccac1136e2b1c0c88392810302ec27b40659ff23d9c7c082ed03b5018e58281d7022a0e32018c115013100461a380b90061001e003801100c60194040807120d101960318007002200049588aed00b5018e00380010022000c031806505ca0342032c06305b2001c000801101364454958815b031e000c21382a70b9603ec533837700ca0b1a068c2d9013606dc0b2816d222a04dc2268443091a13140308045054e0432031c0070022000404d81b702ca05b49588003056e00dc02d805514cd016e08c80ed25b2287201bc2bf0b9614dc15b82e908a2037c068842105b6016c03140078006001c2e685c9090a0004248812905b246ec172812b084243d49db81b7066209a404a80368257113483440b18162141a094c64d000e17342e48001000612142fe8491025614a494f81288257114409e4037a596275401b4007800e19ea094caed003d0476375867c82370a5418640338a5200cc33e411781e2139a089cff920263a6c7c19009038e404201cc317007103362a5895521fe17ec12880cd043a1bc401d843904d5043e2cc82750b8d0436221841702a104061aa82c681d33c8c913900481cf1a3434b403f8c8a00fa06ec55f0201025e04b9428819f09b424240cb877e1182039c31d1cb500560a6935680230054002801100df1144033401180de0b6400a800500e200040338443092a01cc00883d707b2085c10c86b70a4e001400184c503a64c9452c839903dd004600a800500e201bc16c800100ce125403980a7002101ce001906b195e13140e980a714b212ba038c44d00cd01be174801521ea005400284df00cd018607881d2808b1cc415e4015808a005418f825100c200046574061802a0114172800105b241ac4aa8003098a074c030807302520bec53b8a6701cd0186105815920d62554001847b088600ec18280cd068a29dc073804305160bea00ac06f008a) (ReplayFast.packedGroup 6 0xa2c04285070136445409b80b68037001c1718005009a00042268495088602e413e808305ce0b7400183af003a01fc00d82bf0a6e105c8078478803b026c88a813702da09542f8401b800e0b8c22683a9075e1254173807f003307cc062401594ce2872008ca9704ee000c050830b0c0a06ec51580dd065601b4603400d81260622002c00d0002001c16e82e30006004400280890122107420d80150b92359c60084850032008c867801b04c203d200dc55d0c26458c1ac818b07f9006601692110762058c1f64015801a004420e80050f820034008841b083a001c00282e30006012c1184011801a000400382dd0006004400c85c9002a0f7c46b8cb9042e12142948009253d005600c8001000600740928015000e0b8c16e8001001a004400c801b05fa27545c64015800200640018014803b1aec019401b8b92049c210864f0d1e0d0c9e08bea8033019c008c003001a00442e4845f0032000c00680110b9212142fe844d0c9a105c000800705ce0b8c2ae83f5001a172400382dd13aa0bf40758003001a17242428001000e0b744ea80330c56181426286bb264a049c84a82290689006600180110002005637680328023003423d8001000e0b7417180750b9e456c0a685ad002247cc00a806b13aa03b2008c057075e0302006c0030002006c0038011000a19ec294800d180232cc05182dd05c6117c001841f003a0064029400d8002006c0038011000a19ec659809101120b9c16e82e300061064221844d0082000c0cd8199196644946b3864d031e00344ea829d053228742d09163060a2a1c0878eff1e023c1428a84d1023d003e7428efb1eea3e9402f8fa0801b003413083b1070e003a00dc011000a006c3e0800700360044171841f0032007a00ec005083e08546b9868f00e6060200dc4950036004400380050122022400082e708861234226802105ba1bc417183b1077e007401a89d5011e0bbc0de401d800a0b7417380030336150437883b1003a500c0b285070792147a00ec0ef0a424af200dc47b000e00041cf83af07520f7c0e0401180360044000800705ba007409b8cb3212a06dc33d9125222a10946b98a9b20da0e74969401d884e12540008011000e006c09b911505ce0b7400186f10886123421280b7003900969e08558803b44540db817d0606141c61083b1040a03ec20985050bd2032a00dc42700220056003800104aa0b9c16e8003036e06e4221816d033500462138015000e004400082dd0a8e123433d84250006117c3158303081e134c0244015800e00441d7800105ce029c4e7812d000e00441d7849508f6015a008c4270002001c17182e7073e000c0088443091a113424a8529002a0ec48ec89cf0cf610940f9800308be0e4c04c840f01aa178200ac0010ddd004600382e305ce000c00a862d22fa110c22684950962273c58d809900220e4a00ac00705c60b9c0018071092a0f9412c40118a5e06445a9400f877e0bfc14f8223043608a42c4839d20e606d2004d11f0761001e003800300020024007809b002200542e693c9026e0afc16c9094802b00441e1809b036e28b4316816502da130c73082570de2053c2f38045002a0adc17b8036802b0b64153818a8023026c0db80110b9a07148929115057e0b641cd935122c60df2008c09b036e28b40c7862d22fa20940b584c30c1e055c12b813b222a009c37883990aa20b1c03b8377054e0892007c00900220004001800f000e005406f845e802b002400880010006003c00382d900274efc22f828d05f9004600780090002001c001862d104a183c42380110026006c0428141002a0b1c166816f02ce015434582b68037001c00180010012003c00984c3002218b43078825108e18343088051195e443c1eb80fd0862085c10c82df0a4a13a413e8479095e4d9c0f982ad0036018c04f8698803711ec246823c80270044316860f104a211c00980850282005416382df27b5004e1ec83d701fa10c48388217043205a402a868b03110046316860f0c220bac16c82e504f203f45cc80850022130c0098207050604041f3843f1fee3e047fd812f1fe9004e13c81670aa641ac0c5826124d2418c153828b181d004607e862d0c22209417593db01fe04041528ff31d2a3e0410788c4801f002400080070006004400785cd0572004c148845e8027173415f808b057212443268d290542168420f845114ce2a1c0fe810f1dfd003e008800f0012000400380030c5a45f441284c30c1a183c00983c1068a088410c839907ae46643788549015601dc2468225143a2e340eb856101a5004e003862d0c1e003c261882522fa00440048001002629dc0a0801505be01bc00d839918ae0734345820727b9006e66392f9003a115415080b8802b0ba407081008027001c316860f0c1a003c412801109820004657910f07ae0a0c10b8219073213a466382d3089600aa008c0070012000400180110c9a4efc24885cd0c56121429485a1003606a455485bd0816106453381351f8602a47ec4011801e001c02782e505b2002400080030c5a20943068015002244141288a77050604042c58f9f004a3fe2008c003000e0004004800f009e18b416c82e5104a0054307860d06aa45f426184c1002232bc8358a7720c6004c01382a7005e01947cf402f8de245f400180d314ce35ac7d58fa90156)) (q (ReplayFast.packedGroup 5 0x6a010c60d07620a0c88f9211087e08841788b99069201e200fc00f002e001c316861122fa2094004800505ba0b8c00184c7001a152c53383b10046447c908823b04420754352400f8022000400382e705ba0b8c1d783a907be007c00792271d5a0454062400f9cfa3cd40078ef6803f000400383df075e005c316860d22fa2094004800505ce0b741718003003e130c141845500422e641938217044633348714021905e42e4807862505e201e200fc001000e0f7c00b862d0c2245f441280110012001417382dd05c6000c26384470042008c11d81b320c6007c0f24023883e108404982ad01fd0086001882f2172418c03c801f812603c2008c01700020024002800705ce0b8c412862d0c1a184432e8015075e0f7c34c801f05061a6400181b308f2143400880930b15007e16b8195003e0fa49138bfa803f3afc7988a9f1e89005e00382e3002e000402d401d8176121200bc0010012001400382dd05c6000c00b809b0842040c00c800314ce05fc11d401981360afc15b921b04aa04fc8388086802f0004004800705ce0b8c00c8017002a0ebc1d483df003a087c0fa811503650076085865b018a04544b88c80802f00640008009003a299c003800505c6037c16e8b9905ce000c06d8605002d0076000800705c612bc17383df003700c40d940198002002400382e301c61a6200bc545271a41c4188401580060214533401182220cec990400f986a0f8a004c005000e0b9c16e82e30006013400080b904fa020c007862d0886004404d911502d600740044011801e0134003844322fa000c261862d09621254246800505c6000405c827d01060b9c16e80110de2154404782f90516021425780e901ae0052008c00f000e0134316844322fa000c26184b1092a123400282e3000202e413e815908f60ebc1d4801100a208f400b93670216082427c83a70af608e405f8382802f03a400ac017149213d41794011809a001c00783af040e0a0c1d480030c5a1254246800505c6000405c827d010611ec173808f020a101436a83d3045a403c02c8018801f001c1718005009a000417382dd0006110c22684c50356006c007809b222a04dc0b5816d03360afc05b85a70762009429b400f892a006c378800705c600140268001089a13142468443017209f4041815908f60b9c16e8003001e07740fc81f1240a01a42768061008e00ec03d85530085003e00a849500361bc42268443000e0014171804d000202e413e808302b211ec17382dd073e000c1d8807f06f60afc29b85cb082e403c0528051010a004400740158036110c00382e3000a013400080b905ce0b740018015095e) (q (ReplayFast.packedGroup 4 0x2e0068005000e0b8c00485cd00020afc049808b05720b9c16e80030016007433d841f0b12184469490af04fe344c05991dc80170034002800705c600242e68001057e024c15c82e705ba000c00e867b083e184c0058d28801b001400380090b9a000400182dd0cf6004c00480050b9a000c29480010cfa1bb48928443000e0b8c15f809301161134253867b08f6026c08e82b90c9a117c00785a10522130401f800c801f001c17182dd05ce001400485cd00020afc049844d00064494221808b094e14a433e86ed0cf611ec04d811d0572193422f84c70b420a44030800d801a299c1e3824103ae03442788a7c801b12bc5a480ec8013001400382dd05c6000c00080170012026c15f85cb090a184c04d82bf0b9606dc0b59115003215dc1d84009801e005c0008009000e0b8c4128b8d01da28740068a77140e0d1485c8219233207642418a96801b003c00382e3002e0b9c0048001171a0ebc1ef800d0986115400881d6801b003c00382e3002e001416e82e7001228745c6862d0c22000c50f800d088e11e40f081168023036409a400f800a001c1718001001e026c15f85cb002e002416e8003104a055c0bf8421047601e2007c01700020024002800705ce0b741718011104a18b43078611001e0054257801f098611540148021245e) (ReplayFast.packedGroup 1 0x12e001400485cd000e0b741718003000214a415f8093001a002c06f8b991966107c427862504c1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32075 : (runProg 6 (evenMask 217) (s32075,get4 s32075 0) p32075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h20 h26 h86 h88 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u118 (R u102 (R u86 Z2789 86) 102) 118)
  have u120 := (R u118 (R u102 (R u86 Z2795 86) 102) 118)
  have u114 := (R u118 (R u102 (R u86 Z2798 86) 102) 118)
  have u126 := (R u118 (R u102 (R u86 Z2799 86) 102) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32075 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R Z7646 u98 98),(R u1 Z3 1)⟩,⟨Z716,(R (R (R Z4825 u26 26) u90 90) u126 126),Z716,Z716⟩,⟨(R Z1786 u36 36),(R Z5740 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2920 49),Z6592,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R Z4046 u126 126),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z938 u20 20),(R (R (R Z4976 u26 26) u90 90) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2040,Z6016,Z2040,Z2040⟩,⟨Z3124,Z6916,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z344 79),(R Z4360 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1180 u88 88),(R Z5210 u20 20),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2301,Z6202,Z2301,Z2301⟩,⟨Z3327,(R Z7206 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z545 79),(R Z4692 u126 126),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1465,(R Z5463 u126 126),Z1465,Z1465⟩,⟨(R u49 Z2515 49),(R Z6380 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3589,Z7423,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3832,Z7697,(R u65 Z27 65)⟩,⟨(R u79 Z747 79),Z4878,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),(R Z5829 u120 120),(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨Z2965,Z6660,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z200 1),(R Z4110 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z969,Z5034,Z969,Z969⟩,⟨Z2096,(R Z6062 u98 98),Z2096,Z2096⟩,⟨(R Z3201 u54 54),Z6985,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z386,(R (R (R Z4412 u26 26) u90 90) u120 120),Z386,Z386⟩,⟨(R Z1283 u90 90),(R (R (R (R Z5234 u20 20) u26 26) u90 90) u126 126),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2342,(R Z6238 u88 88),Z2342,Z2342⟩,⟨Z3403,(R Z7233 u108 108),Z3403,Z3403⟩⟩,⟨⟨Z591,Z4733,Z591,Z591⟩,⟨Z1503,(R (R Z5528 u26 26) u90 90),Z1503,Z1503⟩,⟨Z2594,Z6436,Z2594,Z2594⟩,⟨Z3641,(R (R Z7502 u88 88) u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R (R Z7743 u98 98) u108 108),(R u1 Z44 1)⟩,⟨(R u15 Z764 15),(R Z4904 u20 20),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1952 102),(R (R Z5867 u120 120) u126 126),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 Z3056 127),(R Z6734 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4194 u20 20),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1023,(R Z5069 u20 20),Z1023,Z1023⟩,⟨(R u106 Z2172 106),Z6112,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3253 127),Z7047,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4464,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1376,(R (R Z5289 u20 20) u120 120),Z1376,Z1376⟩,⟨(R u106 Z2381 106),Z6282,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3465,Z7266,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z621 15),Z4757,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5573 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2652,Z6497,Z2652,Z2652⟩,⟨Z3696,(R (R Z7523 u88 88) u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3994 u26 26) u90 90),(R Z7847 u108 108),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4935 u20 20),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1990,Z5964,Z1990,Z1990⟩,⟨Z3092,(R Z6834 u108 108),Z3092,Z3092⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4240 u20 20),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u86 Z1119 86),Z5136,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2214,Z6172,Z2214,Z2214⟩,⟨(R u63 Z3270 63),(R Z7131 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4634,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1428,(R (R Z5418 u26 26) u90 90),Z1428,Z1428⟩,⟨Z2465,Z6336,Z2465,Z2465⟩,⟨Z3524,(R (R Z7315 u88 88) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z680,(R (R Z4783 u20 20) u126 126),Z680,Z680⟩,⟨Z1659,Z5639,Z1659,Z1659⟩,⟨(R u63 Z2826 63),(R Z6548 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3733,(R (R Z7560 u88 88) u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3774,(R Z7662 u108 108),(R u1 Z7 1)⟩,⟨Z721,Z4836,Z721,Z721⟩,⟨(R u100 Z1796 100),(R Z5747 u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2930 49),(R Z6611 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u100 Z176 100),Z4064,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z948,(R Z4988 u120 120),Z948,Z948⟩,⟨(R (R Z2053 u36 36) u38 38),Z6034,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z3138 63),(R (R Z6949 u88 88) u98 98),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z354,(R (R Z4374 u26 26) u90 90),Z354,Z354⟩,⟨Z1192,(R Z5218 u20 20),Z1192,Z1192⟩,⟨Z2313,Z6210,Z2313,Z2313⟩,⟨Z3352,(R Z7211 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z556 79),(R Z4700 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1473,Z5504,Z1473,Z1473⟩,⟨(R u113 Z2531 113),(R Z6388 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3614,(R Z7444 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3848,Z7706,(R u65 Z31 65)⟩,⟨(R u79 Z751 79),Z4890,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R Z5834 u126 126),Z1871,Z1871⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6676 u108 108),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4122 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1004,Z5049,Z1004,Z1004⟩,⟨(R Z2108 u42 42),Z6080,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3234 63),(R Z6994 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4416 u26 26) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1341,(R (R Z5244 u20 20) u120 120),Z1341,Z1341⟩,⟨Z2347,Z6246,Z2347,Z2347⟩,⟨Z3418,Z7241,Z3418,Z3418⟩⟩,⟨⟨Z602,Z4738,Z602,Z602⟩,⟨(R u86 Z1528 86),(R (R Z5534 u26 26) u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2610 49),(R Z6454 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3649,(R (R Z7507 u88 88) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R Z7753 u98 98),(R u65 Z64 65)⟩,⟨(R u15 Z768 15),Z4916,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1959 102),(R Z5871 u126 126),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z3063 127),(R Z6759 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u86 Z276 86),(R (R (R Z4199 u20 20) u26 26) u90 90),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1049,(R (R Z5088 u26 26) u90 90),Z1049,Z1049⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6124,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u127 Z3258 127),(R Z7083 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4502 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,(R Z5299 u20 20),Z1390,Z1390⟩,⟨(R u102 Z2389 102),(R Z6295 u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3491,Z7274,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z645 79),Z4766,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,(R (R Z5577 u26 26) u90 90),Z1629,Z1629⟩,⟨(R u100 Z2681 100),Z6520,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3706,(R (R Z7527 u88 88) u98 98),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4002,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4955,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2010,Z5980,Z2010,Z2010⟩,⟨Z3101,(R Z6864 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z314 15),(R Z4248 u20 20),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R u86 Z1123 86) u88 88),Z5146,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨(R Z2238 u108 108),(R Z6179 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3274 63),Z7181,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z496,Z4642,Z496,Z496⟩,⟨Z1438,(R (R Z5425 u26 26) u90 90),Z1438,Z1438⟩,⟨Z2478,(R Z6352 u88 88),Z2478,Z2478⟩,⟨Z3543,(R Z7343 u98 98),Z3543,Z3543⟩⟩,⟨⟨Z691,Z4807,Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5650 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2855 u117 117) u120 120),(R Z6554 u98 98),(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩,⟨Z3741,(R Z7588 u98 98),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R Z7673 u108 108),(R u1 Z18 1)⟩,⟨(R u15 Z730 15),(R Z4846 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1800 100),(R (R Z5751 u120 120) u126 126),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2946 113),Z6628,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u100 Z182 100),Z4076,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z952,Z5006,Z952,Z952⟩,⟨(R u102 Z2060 102),Z6042,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3163 127),(R Z6956 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z365,(R (R Z4390 u26 26) u90 90),Z365,Z365⟩,⟨Z1247,(R (R (R Z5222 u20 20) u26 26) u90 90),Z1247,Z1247⟩,⟨Z2319,Z6220,Z2319,Z2319⟩,⟨Z3372,(R Z7217 u98 98),Z3372,Z3372⟩⟩,⟨⟨Z579,Z4714,Z579,Z579⟩,⟨Z1483,(R (R Z5510 u26 26) u90 90),Z1483,Z1483⟩,⟨(R u113 Z2538 113),Z6404,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3618,(R Z7469 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R Z7718 u108 108),(R u1 Z36 1)⟩,⟨(R u79 Z755 79),Z4894,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1894 u38 38),(R Z5854 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3024 63),Z6700,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4138,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1011,(R Z5053 u126 126),Z1011,Z1011⟩,⟨(R u106 Z2115 106),Z6090,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3241 63),(R Z7000 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4428,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1357,(R Z5260 u20 20),Z1357,Z1357⟩,⟨Z2358,(R Z6256 u98 98),Z2358,Z2358⟩,⟨Z3436,(R Z7250 u98 98),Z3436,Z3436⟩⟩,⟨⟨Z612,Z4747,Z612,Z612⟩,⟨(R (R Z1549 u90 90) u126 126),(R (R (R Z5539 u26 26) u90 90) u120 120),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u113 Z2624 113),Z6468,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3666,(R (R Z7512 u88 88) u98 98),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z3918 u26 26) u90 90),(R (R Z7760 u98 98) u108 108),(R Z87 u98 98)⟩,⟨(R u79 Z788 79),(R (R (R Z4923 u20 20) u26 26) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u118 (R u102 Z1966 102) 118),Z5918,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨Z3079,(R (R Z6796 u88 88) u98 98),Z3079,Z3079⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4208 u20 20),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1063,(R (R Z5104 u26 26) u90 90),Z1063,Z1063⟩,⟨Z2191,Z6136,Z2191,Z2191⟩,⟨(R u127 Z3262 127),(R Z7091 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4538,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,(R Z5305 u20 20),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6306,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3498,Z7282,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z656 79),(R Z4771 u20 20),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1645,(R (R Z5582 u26 26) u90 90),Z1645,Z1645⟩,⟨(R u49 Z2712 49),(R Z6536 u98 98),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3722,(R Z7539 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z864,Z4964,Z864,Z864⟩,⟨Z2024,Z5988,Z2024,Z2024⟩,⟨Z3112,(R Z6903 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4314 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1153,Z5178,Z1153,Z1153⟩,⟨Z2249,Z6186,Z2249,Z2249⟩,⟨(R (R Z3316 u120 120) u126 126),Z7191,(R (R Z3316 u120 120) u126 126),(R (R Z3316 u120 120) u126 126)⟩⟩,⟨⟨(R Z506 u90 90),Z4674,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1442 u90 90),(R (R (R Z5430 u26 26) u90 90) u126 126),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2503 u108 108),(R Z6359 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3557,(R Z7359 u98 98),Z3557,Z3557⟩⟩,⟨⟨Z703,(R (R Z4814 u26 26) u90 90),Z703,Z703⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5661,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2880 u54 54),(R Z6566 u98 98),(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨Z3758,Z7620,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R Z7690 u98 98),(R u65 Z22 65)⟩,⟨(R u79 Z743 79),(R Z4856 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1851 100),(R Z5825 u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2955 113),Z6640,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u100 Z186 100),Z4098,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z964,(R Z5011 u126 126),Z964,Z964⟩,⟨(R u102 Z2071 102),Z6052,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3196,Z6975,Z3196,Z3196⟩⟩,⟨⟨Z377,(R (R Z4404 u26 26) u90 90),Z377,Z377⟩,⟨Z1274,(R (R (R Z5229 u20 20) u26 26) u90 90),Z1274,Z1274⟩,⟨Z2331,Z6231,Z2331,Z2331⟩,⟨Z3380,Z7227,Z3380,Z3380⟩⟩,⟨⟨Z586,(R Z4724 u120 120),Z586,Z586⟩,⟨Z1496,(R (R Z5519 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u49 Z2545 49),Z6420,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3633,(R Z7494 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R Z7735 u98 98),(R u1 Z40 1)⟩,⟨(R u15 Z760 15),Z4899,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1901 102),Z5858,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z3045 127),Z6719,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z247,Z4174,Z247,Z247⟩,⟨(R Z1018 u88 88),(R Z5062 u20 20),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2128,Z6102,Z2128,Z2128⟩,⟨(R u127 Z3249 127),(R Z7039 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4456,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R Z5266 u20 20),Z1369,Z1369⟩,⟨(R u106 Z2375 106),Z6272,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3456,Z7258,Z3456,Z3456⟩⟩,⟨⟨(R Z616 u108 108),Z4753,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5562 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),Z6484,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3684,(R Z7518 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3980,(R Z7811 u108 108),(R u1 Z100 1)⟩,⟨(R u79 Z792 79),(R Z4931 u20 20),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1978,Z5956,Z1978,Z1978⟩,⟨Z3086,Z6818,Z3086,Z3086⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4232 u20 20),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u118 (R u86 Z1109 86) 118),(R (R (R Z5112 u26 26) u90 90) u120 120),(R u118 (R u86 Z1109 86) 118),(R u118 (R u86 Z1109 86) 118)⟩,⟨Z2198,(R Z6152 u108 108),Z2198,Z2198⟩,⟨(R u63 Z3266 63),Z7119,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z459,Z4548,Z459,Z459⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5309 u20 20) u126 126),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6316,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3517,(R Z7308 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z660 79),(R Z4778 u20 20),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1654 u88 88),(R (R (R Z5586 u26 26) u90 90) u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 Z2808 63),(R Z6542 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3727,(R Z7549 u88 88),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z152,Z4036,Z152,Z152⟩,⟨(R u86 Z902 86),(R (R Z4971 u26 26) u90 90),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z2029,Z5996,Z2029,Z2029⟩,⟨(R Z3120 u108 108),Z6910,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z335 79),Z4340,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1174,(R (R Z5191 u120 120) u126 126),Z1174,Z1174⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6194 u98 98),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3323,(R Z7202 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z531 15),(R Z4682 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1446 u90 90),Z5443,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u49 Z2510 49),(R (R Z6364 u88 88) u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3575,(R (R Z7401 u88 88) u98 98),Z3575,Z3575⟩⟩,⟨⟨Z709,(R (R Z4821 u26 26) u90 90),Z709,Z709⟩,⟨(R (R Z1737 u38 38) u42 42),Z5727,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2884,Z6576,Z2884,Z2884⟩,⟨Z3762,(R Z7638 u108 108),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3769,(R (R Z7647 u98 98) u108 108),(R u1 Z4 1)⟩,⟨Z718,Z4827,Z718,Z718⟩,⟨(R Z1787 u36 36),Z5741,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2921 49),Z6600,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R Z4048 u126 126),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z939 u20 20),(R (R Z4977 u26 26) u90 90),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2050,Z6020,Z2050,Z2050⟩,⟨(R u63 Z3125 63),(R Z6927 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4364,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1181,(R Z5211 u20 20),Z1181,Z1181⟩,⟨Z2303,Z6204,Z2303,Z2303⟩,⟨Z3328,(R Z7208 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z550 79),Z4694,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1466,Z5495,Z1466,Z1466⟩,⟨(R u49 Z2518 49),(R (R Z6383 u88 88) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3595,(R Z7429 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3842,Z7699,(R u65 Z28 65)⟩,⟨(R u79 Z748 79),Z4881,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 (R Z1867 u98 98) 100),Z5830,(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨(R Z2986 u42 42),Z6664,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4112 u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z998,Z5042,Z998,Z998⟩,⟨(R Z2104 u42 42),(R Z6063 u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3202 u54 54),Z6986,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z390,(R (R Z4413 u26 26) u90 90),Z390,Z390⟩,⟨(R Z1285 u90 90),(R Z5236 u20 20),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2343,(R Z6240 u88 88),Z2343,Z2343⟩,⟨Z3412,Z7234,Z3412,Z3412⟩⟩,⟨⟨Z593,(R Z4734 u20 20),Z593,Z593⟩,⟨Z1504,(R (R (R Z5529 u26 26) u90 90) u120 120),Z1504,Z1504⟩,⟨(R u49 Z2597 49),Z6440,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3642,(R Z7503 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R (R Z7749 u98 98) u108 108),(R u1 Z45 1)⟩,⟨(R u15 Z765 15),(R (R Z4907 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u118 (R u102 Z1953 102) 118),(R Z5868 u126 126),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R u127 Z3057 127),(R Z6750 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4196 u20 20),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1044 u22 22),(R (R Z5070 u20 20) u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u106 Z2181 106),(R Z6116 u88 88),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3254 127),(R Z7048 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z429,Z4482,Z429,Z429⟩,⟨Z1381,(R Z5290 u20 20),Z1381,Z1381⟩,⟨(R u102 Z2383 102),Z6284,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3467,(R Z7267 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z622 15),Z4763,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5574 u26 26) u90 90) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2658,Z6508,Z2658,Z2658⟩,⟨Z3697,(R (R Z7524 u88 88) u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3996 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4936 u20 20) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2001,Z5966,Z2001,Z2001⟩,⟨Z3094,(R Z6841 u98 98),Z3094,Z3094⟩⟩,⟨⟨Z300,(R (R Z4242 u20 20) u120 120),Z300,Z300⟩,⟨(R u118 (R u86 Z1120 86) 118),Z5140,(R u118 (R u86 Z1120 86) 118),(R u118 (R u86 Z1120 86) 118)⟩,⟨Z2230,Z6174,Z2230,Z2230⟩,⟨(R u63 Z3271 63),(R Z7147 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z486,Z4636,Z486,Z486⟩,⟨Z1429,(R (R Z5419 u26 26) u90 90),Z1429,Z1429⟩,⟨Z2475,Z6340,Z2475,Z2475⟩,⟨Z3525,(R Z7319 u88 88),Z3525,Z3525⟩⟩,⟨⟨Z688,(R (R Z4799 u26 26) u90 90),Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5640 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2849 127),(R (R Z6550 u98 98) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3735,(R Z7565 u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R Z7668 u108 108),(R u1 Z8 1)⟩,⟨Z722,Z4838,Z722,Z722⟩,⟨(R u100 Z1797 100),Z5748,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2932 49),(R Z6612 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z4066 u26 26) u90 90),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z949,Z4991,Z949,Z949⟩,⟨(R Z2055 u36 36),Z6036,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z3139 63),(R Z6952 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z356,(R (R Z4376 u26 26) u90 90),Z356,Z356⟩,⟨Z1202,(R (R Z5219 u20 20) u120 120),Z1202,Z1202⟩,⟨Z2315,Z6212,Z2315,Z2315⟩,⟨Z3355,(R Z7212 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z557 79),Z4704,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1478,(R Z5506 u120 120),Z1478,Z1478⟩,⟨(R u113 Z2532 113),(R Z6392 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3615,(R Z7446 u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R Z7707 u108 108),(R u65 Z32 65)⟩,⟨(R u79 Z752 79),(R Z4891 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1885,(R Z5835 u120 120),Z1885,Z1885⟩,⟨(R u106 Z2994 106),(R Z6680 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4124 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1005,(R Z5050 u126 126),Z1005,Z1005⟩,⟨(R u106 Z2110 106),(R Z6083 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3235 63),(R Z6995 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z401,(R (R (R Z4418 u26 26) u90 90) u126 126),Z401,Z401⟩,⟨Z1343,(R Z5245 u20 20),Z1343,Z1343⟩,⟨Z2348,Z6248,Z2348,Z2348⟩,⟨Z3420,(R Z7243 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z603,Z4740,Z603,Z603⟩,⟨Z1529,(R (R Z5536 u26 26) u90 90),Z1529,Z1529⟩,⟨(R u113 Z2621 113),(R Z6456 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3651,(R Z7508 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R (R Z7754 u98 98) u108 108),(R u65 Z66 65)⟩,⟨(R u79 Z785 79),Z4917,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u118 (R u102 Z1960 102) 118),(R (R Z5872 u120 120) u126 126),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨Z3068,Z6760,Z3068,Z3068⟩⟩,⟨⟨(R u102 Z277 102),(R (R (R Z4200 u20 20) u26 26) u90 90),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u86 Z1051 86),Z5090,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6128,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u127 Z3259 127),(R Z7084 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4512 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,(R (R Z5300 u20 20) u120 120),Z1392,Z1392⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6296 u88 88),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3493,Z7275,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z646 79),(R Z4767 u126 126),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1630,(R (R (R Z5578 u26 26) u90 90) u120 120),Z1630,Z1630⟩,⟨(R u100 Z2683 100),Z6522,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3716,(R (R Z7528 u88 88) u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4960,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,Z5982,Z2015,Z2015⟩,⟨Z3106,Z6865,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4250 u20 20) u126 126),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1129,Z5166,Z1129,Z1129⟩,⟨(R Z2240 u108 108),(R Z6180 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3296 127),(R Z7183 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4644,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1439,(R (R Z5427 u26 26) u90 90),Z1439,Z1439⟩,⟨Z2479,(R Z6354 u88 88),Z2479,Z2479⟩,⟨Z3547,(R Z7348 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z694,Z4811,Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5655,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2865,(R Z6556 u98 98),Z2865,Z2865⟩,⟨Z3746,(R Z7591 u98 98),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R Z7678 u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z734 15),Z4851,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1801 100),(R Z5752 u126 126),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2947 113),Z6632,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u100 Z183 100),Z4078,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z960,Z5008,Z960,Z960⟩,⟨Z2065,Z6044,Z2065,Z2065⟩,⟨(R u127 Z3166 127),(R Z6961 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z366,(R (R Z4392 u26 26) u90 90),Z366,Z366⟩,⟨(R Z1259 u26 26),(R (R (R Z5223 u20 20) u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2326,Z6222,Z2326,Z2326⟩,⟨Z3373,Z7218,Z3373,Z3373⟩⟩,⟨⟨Z580,Z4715,Z580,Z580⟩,⟨Z1490,(R (R Z5515 u26 26) u90 90),Z1490,Z1490⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),(R Z6410 u98 98),(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩,⟨Z3619,(R Z7490 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R Z7724 u108 108),(R u1 Z37 1)⟩,⟨(R u79 Z757 79),(R Z4895 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1896 u38 38),Z5855,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3025 63),Z6708,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4146,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1012,(R Z5054 u120 120),Z1012,Z1012⟩,⟨(R u106 Z2116 106),Z6092,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3244 63),(R Z7017 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z405 u88 88),Z4438,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1361,(R Z5262 u20 20),Z1361,Z1361⟩,⟨Z2364,Z6260,Z2364,Z2364⟩,⟨Z3437,(R Z7251 u98 98),Z3437,Z3437⟩⟩,⟨⟨(R Z613 u108 108),(R Z4748 u120 120),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1553,(R (R Z5540 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u113 Z2632 113),Z6472,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3668,(R Z7513 u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z88,Z3958,(R (R Z7762 u98 98) u108 108),Z88⟩,⟨(R u79 Z789 79),(R Z4924 u20 20),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u118 (R u102 Z1970 102) 118),(R Z5934 u108 108),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨Z3082,(R (R Z6801 u88 88) u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u86 Z285 86),(R Z4210 u20 20),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1075 u117 117),(R (R Z5109 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2192,Z6140,Z2192,Z2192⟩,⟨(R u127 Z3263 127),(R Z7092 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4542 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,(R (R Z5306 u20 20) u126 126),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6308,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3500,(R Z7283 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z657 79),(R Z4772 u20 20),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1648,(R (R (R Z5583 u26 26) u90 90) u126 126),Z1648,Z1648⟩,⟨(R u49 Z2717 49),(R Z6538 u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3724,(R (R Z7541 u88 88) u108 108),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z139,Z4028,Z139,Z139⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4966 u26 26) u90 90),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2025,(R Z5990 u98 98),Z2025,Z2025⟩,⟨Z3115,Z6905,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4315 u26 26) u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1154,(R Z5184 u120 120),Z1154,Z1154⟩,⟨Z2252,Z6188,Z2252,Z2252⟩,⟨Z3317,Z7193,Z3317,Z3317⟩⟩,⟨⟨Z512,Z4676,Z512,Z512⟩,⟨(R Z1443 u90 90),Z5431,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2504,(R Z6360 u88 88),Z2504,Z2504⟩,⟨Z3559,(R Z7378 u108 108),Z3559,Z3559⟩⟩,⟨⟨Z704,(R (R Z4815 u26 26) u90 90),Z704,Z704⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5686 u126 126),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2881 u54 54),(R Z6567 u98 98),(R Z2881 u54 54),(R Z2881 u54 54)⟩,⟨Z3759,(R Z7633 u98 98),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R Z7691 u98 98),(R u65 Z23 65)⟩,⟨(R u79 Z744 79),Z4857,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1854 100),Z5826,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2956 113),Z6644,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u100 Z187 100),Z4100,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z965,Z5030,Z965,Z965⟩,⟨(R u100 Z2074 100),Z6054,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z3198 u54 54),(R Z6977 u108 108),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z378,(R (R Z4406 u26 26) u90 90),Z378,Z378⟩,⟨Z1277,(R (R (R Z5231 u20 20) u26 26) u90 90),Z1277,Z1277⟩,⟨Z2338,Z6232,Z2338,Z2338⟩,⟨Z3395,Z7229,Z3395,Z3395⟩⟩,⟨⟨Z588,(R (R Z4726 u120 120) u126 126),Z588,Z588⟩,⟨Z1497,(R (R (R Z5520 u26 26) u90 90) u126 126),Z1497,Z1497⟩,⟨(R u49 Z2549 49),Z6424,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3635,(R (R Z7496 u88 88) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R (R Z7736 u98 98) u108 108),(R u1 Z41 1)⟩,⟨(R u15 Z761 15),(R Z4900 u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1906 102),(R Z5860 u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3049 127),(R Z6721 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4176,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1019 u88 88),(R Z5065 u20 20),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2135,Z6104,Z2135,Z2135⟩,⟨(R u127 Z3250 127),Z7040,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4458 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1370,(R (R Z5267 u20 20) u126 126),Z1370,Z1370⟩,⟨(R u102 Z2376 102),(R Z6276 u108 108),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3458,Z7259,Z3458,Z3458⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4754 u26 26) u90 90),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5563 u26 26) u90 90) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),Z6492,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3686,(R Z7519 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3982 u20 20),(R Z7824 u108 108),(R u1 Z103 1)⟩,⟨(R u79 Z793 79),(R Z4932 u20 20),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1980,Z5958,Z1980,Z1980⟩,⟨Z3087,Z6822,Z3087,Z3087⟩⟩,⟨⟨(R u86 Z290 86),(R Z4234 u20 20),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1110 86),(R (R Z5113 u26 26) u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2204,Z6156,Z2204,Z2204⟩,⟨(R u63 Z3267 63),(R Z7123 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z460,Z4626,Z460,Z460⟩,⟨Z1425,(R (R Z5310 u20 20) u120 120),Z1425,Z1425⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6320,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3519,(R Z7309 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z669,(R Z4780 u20 20),Z669,Z669⟩,⟨Z1655,Z5602,Z1655,Z1655⟩,⟨(R u63 Z2811 63),(R Z6544 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3729,(R (R Z7552 u88 88) u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4038 u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z914 u90 90) u114 114),(R (R Z4973 u26 26) u90 90),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z2030,Z6000,Z2030,Z2030⟩,⟨(R Z3121 u108 108),Z6911,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z340 79),Z4348,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1176 u88 88),(R Z5192 u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6196 u98 98),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3324,(R Z7203 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z539 79),(R Z4684 u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1447,Z5458,Z1447,Z1447⟩,⟨(R u49 Z2511 49),(R Z6372 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3578,(R Z7404 u88 88),Z3578,Z3578⟩⟩,⟨⟨Z712,(R (R Z4822 u26 26) u90 90),Z712,Z712⟩,⟨Z1765,(R Z5731 u126 126),Z1765,Z1765⟩,⟨(R Z2885 u54 54),Z6580,(R Z2885 u54 54),(R Z2885 u54 54)⟩,⟨Z3763,Z7639,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3771,(R Z7648 u98 98),(R u1 Z5 1)⟩,⟨Z719,Z4832,Z719,Z719⟩,⟨(R Z1788 u36 36),Z5743,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2926 49),Z6604,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u100 Z174 100),Z4052,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z940 u20 20),(R (R (R Z4978 u26 26) u90 90) u126 126),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6028,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z3127 63),(R Z6947 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z349,(R (R Z4370 u26 26) u90 90),Z349,Z349⟩,⟨Z1190,(R Z5214 u20 20),Z1190,Z1190⟩,⟨Z2304,Z6206,Z2304,Z2304⟩,⟨Z3347,(R Z7209 u88 88),Z3347,Z3347⟩⟩,⟨⟨(R u79 Z551 79),Z4696,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,(R Z5496 u120 120),Z1470,Z1470⟩,⟨(R u49 Z2520 49),(R (R Z6384 u88 88) u108 108),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3596,(R Z7434 u98 98),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3843,(R Z7700 u108 108),(R u65 Z29 65)⟩,⟨(R u79 Z749 79),(R Z4882 u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z5831 u126 126),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6669,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z206 1),Z4116,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z999,(R Z5044 u120 120),Z999,Z999⟩,⟨(R Z2105 u42 42),(R Z6064 u98 98),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3203 u54 54),(R Z6987 u108 108),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z392,(R (R Z4414 u26 26) u90 90),Z392,Z392⟩,⟨(R Z1286 u90 90),(R Z5239 u20 20),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2344,Z6242,Z2344,Z2344⟩,⟨Z3413,Z7235,Z3413,Z3413⟩⟩,⟨⟨Z594,Z4736,Z594,Z594⟩,⟨Z1510,(R (R Z5530 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u49 Z2598 49),Z6448,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3644,(R Z7504 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R Z7750 u98 98),(R u65 Z62 65)⟩,⟨(R u15 Z766 15),Z4909,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1954 102),(R Z5869 u120 120),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z3061 127),Z6753,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z4197 u20 20) u26 26) u90 90),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1046 u22 22),(R Z5071 u20 20),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6120,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 Z3255 127),(R Z7063 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4492,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R (R Z5291 u20 20) u126 126),Z1388,Z1388⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6290,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3488,Z7272,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z631 15),Z4764,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1606,(R (R Z5575 u26 26) u90 90),Z1606,Z1606⟩,⟨(R (R Z2670 u20 20) u36 36),Z6512,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3699,(R (R Z7525 u88 88) u98 98),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3998,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4952 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2002,Z5968,Z2002,Z2002⟩,⟨Z3096,(R (R Z6843 u98 98) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4244 u20 20) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u118 (R u86 Z1121 86) 118),Z5144,(R u118 (R u86 Z1121 86) 118),(R u118 (R u86 Z1121 86) 118)⟩,⟨(R Z2236 u108 108),Z6176,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3272 63),(R Z7174 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4638 u120 120),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1430,(R (R Z5420 u26 26) u90 90),Z1430,Z1430⟩,⟨Z2476,Z6347,Z2476,Z2476⟩,⟨Z3536,Z7321,Z3536,Z3536⟩⟩,⟨⟨Z689,Z4800,Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5645,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2850 127),(R (R Z6551 u98 98) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3737,(R Z7568 u98 98),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3794,Z7670,(R u1 Z9 1)⟩,⟨Z723,Z4841,Z723,Z723⟩,⟨(R u100 Z1798 100),(R Z5749 u126 126),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2940 113),Z6616,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4068 u26 26) u90 90),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z950,(R Z5001 u126 126),Z950,Z950⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6038,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u63 Z3140 63),(R (R Z6954 u88 88) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z359,(R (R Z4378 u26 26) u90 90),Z359,Z359⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5220 u20 20),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2317,(R Z6214 u108 108),Z2317,Z2317⟩,⟨Z3357,(R Z7214 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z562,(R Z4712 u120 120),Z562,Z562⟩,⟨Z1479,(R (R Z5507 u120 120) u126 126),Z1479,Z1479⟩,⟨(R u113 Z2533 113),(R Z6399 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3616,(R Z7447 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3855,Z7708,(R u65 Z34 65)⟩,⟨(R u79 Z753 79),Z4892,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1886,(R (R Z5836 u120 120) u126 126),Z1886,Z1886⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),(R Z6688 u108 108),(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4134 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1006,(R Z5051 u120 120),Z1006,Z1006⟩,⟨(R u106 Z2112 106),(R Z6084 u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3239 63),(R (R Z6996 u98 98) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4420 u26 26) u90 90) u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1355,(R Z5247 u20 20),Z1355,Z1355⟩,⟨Z2351,Z6250,Z2351,Z2351⟩,⟨Z3432,Z7244,Z3432,Z3432⟩⟩,⟨⟨Z605,Z4743,Z605,Z605⟩,⟨(R u86 Z1534 86),(R (R Z5537 u26 26) u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2622 113),Z6460,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3661,(R Z7509 u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R Z7758 u98 98),(R u65 Z67 65)⟩,⟨(R u79 Z786 79),(R Z4920 u126 126),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u118 (R u102 Z1964 102) 118),Z5886,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨Z3071,(R Z6794 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u86 Z281 86),(R Z4202 u20 20),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u86 Z1052 86),(R (R Z5102 u26 26) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6130 u98 98),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u127 Z3260 127),(R (R Z7085 u88 88) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4522,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R Z5301 u20 20),Z1393,Z1393⟩,⟨Z2401,Z6300,Z2401,Z2401⟩,⟨Z3495,Z7277,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z647 79),(R Z4769 u20 20),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1631,(R (R Z5579 u26 26) u90 90),Z1631,Z1631⟩,⟨(R u100 Z2693 100),Z6524,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3719,(R (R Z7530 u88 88) u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4962,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,Z5984,Z2016,Z2016⟩,⟨Z3108,(R Z6887 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4252 u20 20) u126 126),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1130,Z5167,Z1130,Z1130⟩,⟨Z2241,Z6182,Z2241,Z2241⟩,⟨(R u127 Z3297 127),Z7185,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4646 u126 126),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1440,(R (R (R Z5428 u26 26) u90 90) u120 120),Z1440,Z1440⟩,⟨(R Z2501 u108 108),(R Z6356 u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3553,(R Z7355 u98 98),Z3553,Z3553⟩⟩,⟨⟨Z695,(R Z4812 u126 126),Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5659,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2866,(R Z6558 u98 98),Z2866,Z2866⟩,⟨Z3749,(R (R Z7592 u98 98) u108 108),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7679 u108 108),(R u65 Z20 65)⟩,⟨(R u15 Z741 15),Z4853,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,Z5823,Z1817,Z1817⟩,⟨(R u113 Z2952 113),(R Z6635 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z184,Z4080,Z184,Z184⟩,⟨Z961,(R Z5009 u120 120),Z961,Z961⟩,⟨(R u102 (R u100 Z2067 100) 102),(R Z6046 u88 88),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R (R Z3175 u117 117) u126 126),Z6971,(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩⟩,⟨⟨Z369,(R (R Z4400 u26 26) u90 90),Z369,Z369⟩,⟨(R Z1260 u26 26),(R (R (R Z5224 u20 20) u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2327,Z6224,Z2327,Z2327⟩,⟨Z3376,Z7221,Z3376,Z3376⟩⟩,⟨⟨Z581,Z4716,Z581,Z581⟩,⟨Z1494,(R (R Z5517 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u49 Z2543 49),(R Z6412 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3620,(R (R Z7491 u88 88) u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R Z7733 u98 98),(R u1 Z38 1)⟩,⟨Z758,Z4896,Z758,Z758⟩,⟨Z1897,(R Z5856 u126 126),Z1897,Z1897⟩,⟨(R u63 Z3037 63),Z6714,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4158,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1016,(R Z5058 u20 20),Z1016,Z1016⟩,⟨(R u106 Z2119 106),Z6099,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3247 63),Z7018,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z406,Z4446,Z406,Z406⟩,⟨Z1364,(R Z5264 u20 20),Z1364,Z1364⟩,⟨(R (R Z2370 u38 38) u42 42),Z6264,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3451,(R (R Z7252 u98 98) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z614 u108 108),Z4749,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5541 u26 26) u90 90) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6474 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3670,(R Z7515 u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3976,(R Z7803 u108 108),(R u1 Z91 1)⟩,⟨(R u79 Z790 79),(R Z4926 u20 20),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 (R Z1972 u98 98) 102),Z5950,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨Z3083,(R Z6802 u88 88),Z3083,Z3083⟩⟩,⟨⟨(R u86 Z287 86),(R Z4224 u20 20),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 Z1107 86),(R (R Z5110 u26 26) u90 90),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2193,Z6144,Z2193,Z2193⟩,⟨Z3264,(R Z7097 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z452 65),(R Z4544 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,(R (R Z5307 u20 20) u120 120),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6310 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3505,(R Z7284 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z658 79),(R Z4773 u20 20),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1651,(R (R (R Z5584 u26 26) u90 90) u120 120),Z1651,Z1651⟩,⟨(R u49 Z2719 49),(R Z6539 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3725,(R (R Z7547 u88 88) u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z141,Z4032,Z141,Z141⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4967 u26 26) u90 90),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2027,(R Z5992 u98 98),Z2027,Z2027⟩,⟨(R Z3118 u108 108),Z6906,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4316 u26 26) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1167,Z5185,Z1167,Z1167⟩,⟨Z2261,Z6190,Z2261,Z2261⟩,⟨Z3318,Z7195,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z518 15),Z4678,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1444 u90 90),Z5432,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R Z2505 u108 108),(R (R Z6362 u88 88) u98 98),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3560,(R Z7399 u88 88),Z3560,Z3560⟩⟩,⟨⟨Z706,(R (R Z4818 u26 26) u90 90),Z706,Z706⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5707 u126 126),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2882 u54 54),(R Z6568 u98 98),(R Z2882 u54 54),(R Z2882 u54 54)⟩,⟨Z3760,Z7635,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R (R Z7692 u98 98) u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z745 79),(R Z4858 u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1863 100),(R Z5827 u126 126),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2958 113),Z6652,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z188,Z4104,Z188,Z188⟩,⟨Z966,Z5031,Z966,Z966⟩,⟨Z2083,Z6056,Z2083,Z2083⟩,⟨(R Z3199 u54 54),(R Z6982 u98 98),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z379,(R (R Z4408 u26 26) u90 90),Z379,Z379⟩,⟨Z1280,(R (R (R (R Z5232 u20 20) u26 26) u90 90) u120 120),Z1280,Z1280⟩,⟨Z2339,Z6234,Z2339,Z2339⟩,⟨Z3397,Z7231,Z3397,Z3397⟩⟩,⟨⟨Z589,(R (R Z4728 u120 120) u126 126),Z589,Z589⟩,⟨Z1499,(R (R Z5521 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u49 Z2550 49),Z6428,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3637,(R Z7498 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R Z7740 u98 98),(R u1 Z42 1)⟩,⟨(R u15 Z762 15),(R Z4901 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1912,(R Z5863 u120 120),Z1912,Z1912⟩,⟨(R u127 Z3050 127),(R Z6726 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4180 u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1021 u88 88),(R Z5067 u20 20),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u106 Z2168 106),Z6106,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3251 127),Z7044,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4460 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1371,(R Z5286 u20 20),Z1371,Z1371⟩,⟨Z2378,Z6278,Z2378,Z2378⟩,⟨Z3460,(R Z7260 u108 108),Z3460,Z3460⟩⟩,⟨⟨Z618,Z4755,Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5564 u26 26) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2645,(R Z6494 u98 98),Z2645,Z2645⟩,⟨Z3690,(R Z7521 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3984 u20 20),(R Z7826 u108 108),(R u1 Z104 1)⟩,⟨(R u79 Z794 79),(R Z4933 u20 20),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1981,Z5960,Z1981,Z1981⟩,⟨Z3088,(R Z6829 u98 98),Z3088,Z3088⟩⟩,⟨⟨(R u102 Z291 102),(R Z4236 u20 20),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R (R (R Z5114 u26 26) u90 90) u126 126),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2211,Z6160,Z2211,Z2211⟩,⟨(R u63 Z3268 63),(R Z7128 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4628,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1426,(R (R (R Z5311 u20 20) u120 120) u126 126),Z1426,Z1426⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6328,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3521,(R (R Z7310 u88 88) u98 98),Z3521,Z3521⟩⟩,⟨⟨Z671,(R (R Z4781 u20 20) u120 120),Z671,Z671⟩,⟨(R Z1656 u88 88),Z5604,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z2814 63),(R Z6545 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3730,(R (R Z7557 u88 88) u108 108),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4040 u120 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z917,(R (R Z4974 u26 26) u90 90),Z917,Z917⟩,⟨Z2038,Z6008,Z2038,Z2038⟩,⟨(R Z3122 u108 108),(R Z6912 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z341 79),Z4356,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1177 u88 88),(R (R (R Z5208 u20 20) u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2295,Z6198,Z2295,Z2295⟩,⟨Z3325,(R Z7204 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z543 79),Z4686,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1452,Z5460,Z1452,Z1452⟩,⟨(R u49 Z2513 49),(R Z6375 u88 88),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3579,(R (R Z7406 u88 88) u108 108),Z3579,Z3579⟩⟩,⟨⟨Z714,(R (R (R Z4823 u26 26) u90 90) u120 120),Z714,Z714⟩,⟨Z1782,Z5738,Z1782,Z1782⟩,⟨Z2912,(R Z6584 u108 108),Z2912,Z2912⟩,⟨Z3764,(R Z7643 u98 98),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3773,(R Z7649 u98 98),(R u1 Z6 1)⟩,⟨Z720,(R Z4835 u120 120),Z720,Z720⟩,⟨(R Z1789 u36 36),Z5745,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2929 49),Z6608,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z175,(R Z4054 u20 20),Z175,Z175⟩,⟨(R Z941 u20 20),Z4987,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6032,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3128 63),(R Z6948 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z353,(R (R Z4372 u26 26) u90 90),Z353,Z353⟩,⟨Z1191,(R Z5216 u20 20),Z1191,Z1191⟩,⟨Z2312,Z6208,Z2312,Z2312⟩,⟨Z3351,(R (R Z7210 u88 88) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z555 79),(R Z4698 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,Z5497,Z1471,Z1471⟩,⟨(R u49 Z2524 49),(R Z6387 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3613,Z7435,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3847,Z7704,(R u65 Z30 65)⟩,⟨(R u79 Z750 79),Z4889,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),Z5833,(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6672,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4120 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1000,Z5047,Z1000,Z1000⟩,⟨(R Z2107 u42 42),Z6068,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3232 63),(R Z6992 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z397,(R (R Z4415 u26 26) u90 90),Z397,Z397⟩,⟨Z1287,(R Z5243 u20 20),Z1287,Z1287⟩,⟨Z2345,Z6244,Z2345,Z2345⟩,⟨Z3417,Z7239,Z3417,Z3417⟩⟩,⟨⟨Z599,(R (R Z4737 u26 26) u90 90),Z599,Z599⟩,⟨Z1516,(R (R (R Z5531 u26 26) u90 90) u126 126),Z1516,Z1516⟩,⟨(R u49 Z2608 49),Z6452,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3647,(R Z7505 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R Z7751 u98 98),(R u65 Z63 65)⟩,⟨(R u15 Z767 15),Z4910,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u118 (R u102 Z1958 102) 118),(R (R Z5870 u120 120) u126 126),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u127 Z3062 127),Z6757,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z275,(R (R (R Z4198 u20 20) u26 26) u90 90),Z275,Z275⟩,⟨(R Z1048 u22 22),(R (R Z5072 u20 20) u126 126),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6122,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u127 Z3257 127),(R Z7077 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4500,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,(R Z5298 u20 20),Z1389,Z1389⟩,⟨(R u106 Z2387 106),Z6292,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3489,(R Z7273 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z634 15),(R Z4765 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1617,(R (R (R Z5576 u26 26) u90 90) u126 126),Z1617,Z1617⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6516 u108 108),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3703,(R (R (R Z7526 u88 88) u98 98) u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4000,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4953,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2009,(R Z5976 u88 88),Z2009,Z2009⟩,⟨Z3099,(R Z6844 u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z309 15),(R Z4246 u20 20),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R Z5145 u120 120),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R Z2237 u108 108),(R Z6178 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3273 63),Z7177,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4640 u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1437,(R (R Z5423 u26 26) u90 90),Z1437,Z1437⟩,⟨Z2477,Z6348,Z2477,Z2477⟩,⟨Z3540,Z7332,Z3540,Z3540⟩⟩,⟨⟨Z690,Z4802,Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5648,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2852 127),(R (R Z6552 u98 98) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3739,Z7569,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3797,Z7672,(R u1 Z12 1)⟩,⟨(R u15 Z727 15),Z4845,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1799 100),(R Z5750 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2943 113),Z6620,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z181,Z4072,Z181,Z181⟩,⟨Z951,Z5004,Z951,Z951⟩,⟨(R u102 Z2058 102),Z6040,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z3162 127),(R Z6955 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z363,(R (R Z4380 u26 26) u90 90),Z363,Z363⟩,⟨Z1235,(R (R Z5221 u20 20) u126 126),Z1235,Z1235⟩,⟨Z2318,(R Z6216 u108 108),Z2318,Z2318⟩,⟨Z3359,Z7215,Z3359,Z3359⟩⟩,⟨⟨Z565,Z4713,Z565,Z565⟩,⟨Z1480,(R (R Z5509 u26 26) u90 90),Z1480,Z1480⟩,⟨(R u113 Z2537 113),(R Z6400 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3617,(R (R Z7448 u98 98) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z35,Z3858,Z7712,Z35⟩,⟨(R u79 Z754 79),(R Z4893 u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1893 u38 38),Z5853,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3018,Z6692,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4136 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1010,Z5052,Z1010,Z1010⟩,⟨(R u106 Z2113 106),Z6088,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3240 63),(R Z6997 u98 98),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R Z403 u88 88),Z4426,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1356,(R Z5250 u20 20),Z1356,Z1356⟩,⟨Z2352,(R Z6254 u98 98),Z2352,Z2352⟩,⟨Z3434,(R Z7248 u98 98),Z3434,Z3434⟩⟩,⟨⟨Z608,Z4745,Z608,Z608⟩,⟨(R u86 Z1540 86),(R (R Z5538 u26 26) u90 90),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2623 113),Z6464,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3663,(R Z7511 u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R (R Z7759 u98 98) u108 108),(R u65 Z69 65)⟩,⟨(R u79 Z787 79),(R Z4922 u20 20),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1965 102),(R Z5915 u98 98),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z3073,(R Z6795 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u102 Z282 102),(R Z4206 u20 20),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u86 Z1057 86),(R (R Z5103 u26 26) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2189,(R Z6132 u98 98),Z2189,Z2189⟩,⟨(R u127 Z3261 127),(R (R Z7090 u88 88) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4530,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R (R Z5302 u20 20) u126 126),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6304,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3496,(R Z7278 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4770 u20 20) u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1644,(R (R (R Z5581 u26 26) u90 90) u120 120),Z1644,Z1644⟩,⟨(R (R Z2695 u114 114) u120 120),(R Z6534 u98 98),(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩,⟨Z3721,(R (R Z7534 u88 88) u108 108),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4018,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4963 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2022,Z5986,Z2022,Z2022⟩,⟨Z3110,(R Z6891 u98 98),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4313 u26 26) u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1142,Z5170,Z1142,Z1142⟩,⟨Z2248,Z6184,Z2248,Z2248⟩,⟨(R u127 Z3300 127),(R Z7188 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4648 u126 126),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1441 u90 90),(R (R Z5429 u26 26) u90 90),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R Z2502 u108 108),(R Z6358 u88 88),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3555,(R (R Z7357 u98 98) u108 108),Z3555,Z3555⟩⟩,⟨⟨Z702,(R (R Z4813 u26 26) u90 90),Z702,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5660 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2878,(R Z6560 u98 98),Z2878,Z2878⟩,⟨Z3756,Z7602,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R Z7688 u98 98),(R u65 Z21 65)⟩,⟨(R u79 Z742 79),Z4855,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1850 100),Z5824,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2953 113),(R Z6636 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u100 Z185 100),Z4092,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z962,Z5010,Z962,Z962⟩,⟨(R u102 (R u100 Z2069 100) 102),(R Z6048 u88 88),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨Z3184,(R Z6972 u98 98),Z3184,Z3184⟩⟩,⟨⟨Z372,(R (R Z4402 u26 26) u90 90),Z372,Z372⟩,⟨Z1273,(R (R (R Z5227 u20 20) u26 26) u90 90),Z1273,Z1273⟩,⟨Z2328,Z6230,Z2328,Z2328⟩,⟨Z3378,(R Z7222 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z585,(R Z4720 u126 126),Z585,Z585⟩,⟨Z1495,(R (R (R Z5518 u26 26) u90 90) u120 120),Z1495,Z1495⟩,⟨(R u49 Z2544 49),Z6416,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3632,(R Z7492 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R Z7734 u98 98),(R u1 Z39 1)⟩,⟨(R u15 Z759 15),(R Z4898 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1899 102),(R Z5857 u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3042,(R Z6717 u88 88),Z3042,Z3042⟩⟩,⟨⟨Z244,Z4168,Z244,Z244⟩,⟨(R Z1017 u88 88),(R (R (R Z5059 u20 20) u26 26) u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2125,Z6100,Z2125,Z2125⟩,⟨(R u127 Z3248 127),Z7031,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4454,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R (R Z5265 u20 20) u120 120),Z1366,Z1366⟩,⟨(R (R Z2373 u38 38) u42 42),Z6268,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3452,Z7257,Z3452,Z3452⟩⟩,⟨⟨(R Z615 u108 108),(R Z4751 u20 20),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5560 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6476 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3680,(R (R Z7517 u88 88) u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3978,(R Z7809 u108 108),(R u1 Z92 1)⟩,⟨(R u79 Z791 79),(R Z4929 u20 20),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1977,Z5954,Z1977,Z1977⟩,⟨Z3085,(R Z6805 u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u102 Z288 102),(R Z4230 u20 20),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u86 Z1108 86),(R (R Z5111 u26 26) u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2197,Z6148,Z2197,Z2197⟩,⟨(R u63 Z3265 63),Z7098,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z455,Z4546,Z455,Z455⟩,⟨Z1413,(R Z5308 u20 20),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6312 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3506,(R Z7286 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z659 79),(R Z4776 u20 20),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1653 u88 88),(R (R (R (R Z5585 u26 26) u90 90) u120 120) u126 126),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2806,(R Z6540 u98 98),Z2806,Z2806⟩,⟨Z3726,(R Z7548 u88 88),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z146,Z4034,Z146,Z146⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4968 u26 26) u90 90),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2028,Z5994,Z2028,Z2028⟩,⟨Z3119,Z6908,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z334 79),Z4328,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1168,Z5188,Z1168,Z1168⟩,⟨(R (R Z2263 u36 36) u42 42),Z6192,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3320,(R Z7197 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z519 15),Z4680,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1445,(R Z5440 u120 120),Z1445,Z1445⟩,⟨(R u49 Z2509 49),(R (R Z6363 u88 88) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3572,(R Z7400 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z708,(R (R Z4820 u26 26) u90 90),Z708,Z708⟩,⟨(R (R Z1736 u36 36) u42 42),Z5726,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2883 u54 54),Z6572,(R Z2883 u54 54),(R Z2883 u54 54)⟩,⟨Z3761,Z7637,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R Z7693 u98 98),(R u65 Z25 65)⟩,⟨(R u79 Z746 79),Z4877,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),Z5828,(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,⟨Z2961,(R Z6656 u108 108),Z2961,Z2961⟩⟩,⟨⟨Z194,Z4108,Z194,Z194⟩,⟨Z967,Z5032,Z967,Z967⟩,⟨Z2095,Z6058,Z2095,Z2095⟩,⟨Z3200,Z6983,Z3200,Z3200⟩⟩,⟨⟨Z380,(R (R (R Z4410 u26 26) u90 90) u120 120),Z380,Z380⟩,⟨(R Z1282 u90 90),(R (R (R Z5233 u20 20) u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2340,Z6236,Z2340,Z2340⟩,⟨Z3399,Z7232,Z3399,Z3399⟩⟩,⟨⟨Z590,(R Z4732 u126 126),Z590,Z590⟩,⟨Z1500,(R (R Z5526 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u49 Z2551 49),(R Z6432 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3639,(R Z7501 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R Z7742 u98 98),(R u1 Z43 1)⟩,⟨(R u15 Z763 15),(R (R Z4902 u120 120) u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1923 u117 117),Z5864,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u127 Z3051 127),Z6727,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4184,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1022 u88 88),(R Z5068 u20 20),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u106 Z2169 106),Z6108,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3252 127),Z7046,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4462,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1375,(R Z5288 u20 20),Z1375,Z1375⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6280,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3462,Z7264,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z620 15),Z4756,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5572 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2647,(R Z6496 u98 98),Z2647,Z2647⟩,⟨Z3691,(R (R Z7522 u88 88) u98 98),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z113,Z3992,Z7831,Z113⟩,⟨Z810,(R (R Z4934 u20 20) u120 120),Z810,Z810⟩,⟨Z1989,Z5962,Z1989,Z1989⟩,⟨Z3091,Z6832,Z3091,Z3091⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4238 u20 20),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z5116,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2212,Z6170,Z2212,Z2212⟩,⟨(R u63 Z3269 63),(R Z7130 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4630,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1427,(R (R Z5312 u20 20) u126 126),Z1427,Z1427⟩,⟨Z2454,(R Z6332 u108 108),Z2454,Z2454⟩,⟨Z3522,(R Z7313 u88 88),Z3522,Z3522⟩⟩,⟨⟨Z679,(R Z4782 u20 20),Z679,Z679⟩,⟨(R Z1657 u88 88),(R Z5605 u120 120),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2815 63),(R Z6546 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3732,(R (R Z7558 u88 88) u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4044,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z934,(R (R Z4975 u26 26) u90 90),Z934,Z934⟩,⟨Z2039,(R Z6012 u108 108),Z2039,Z2039⟩,⟨(R Z3123 u108 108),Z6913,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4358 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1179 u88 88),(R Z5209 u20 20),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2300,Z6200,Z2300,Z2300⟩,⟨Z3326,(R (R Z7205 u88 88) u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z544 79),Z4688,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1464,Z5462,Z1464,Z1464⟩,⟨(R u49 Z2514 49),(R Z6376 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3585,Z7412,Z3585,Z3585⟩⟩,⟨⟨Z715,(R (R Z4824 u26 26) u90 90),Z715,Z715⟩,⟨Z1783,Z5739,Z1783,Z1783⟩,⟨(R u49 Z2917 49),Z6588,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3765,(R Z7645 u98 98),Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32075 ok32075)
