import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s25414 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 860264503768612872) (lf 57349) (lf 57349)) (node (lf 61026184060967) (lf 936859779543466058) (lf 61026184060967) (lf 61026184060967)) (node (lf 15034196180) (lf 990907372917112868) (lf 15034196180) (lf 15034196180)) (lf 3440943)) (node (node (lf 2885787659) (lf 860278798225293332) (lf 2885787659) (lf 2885787659)) (node (lf 991289) (lf 990866690986508296) (lf 991289) (lf 991289)) (node (lf 108807751488355205487820840) (lf 891820483057057840) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3391835)) (node (node (lf 5570453523) (lf 14966128676) (lf 5570453523) (lf 5570453523)) (node (lf 114912858267791) (lf 76972793561100) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577896691) (lf 990902975675990090) (lf 16577896691) (lf 16577896691)) (lf 6715398548333900709904)) (node (node (lf 1315106069458231300) (lf 882803389875388466) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 117112149942421) (lf 882786897804951572) (lf 117112149942421) (lf 117112149942421)) (lf 2056439) (lf 116559910174766))) (node (node (node (lf 1409359877) (lf 891817738707189768) (lf 1409359877) (lf 1409359877)) (node (lf 7583703087) (lf 115461539561554) (lf 7583703087) (lf 7583703087)) (node (lf 15101304993) (lf 91266444820518) (lf 15101304993) (lf 15101304993)) (lf 3391803)) (node (node (lf 1140957195) (lf 891794096455729172) (lf 1140957195) (lf 1140957195)) (node (lf 178127595274309) (lf 909801896485978120) (lf 178127595274309) (lf 178127595274309)) (node (lf 16040943787) (lf 945870276460675120) (lf 16040943787) (lf 16040943787)) (lf 3309923)) (node (node (lf 14295408773) (lf 945860936248999974) (lf 14295408773) (lf 14295408773)) (node (lf 123709085573265) (lf 8117450174931155845132) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712114389) (lf 1062970465587101788) (lf 16712114389) (lf 16712114389)) (lf 116557896908816)) (node (node (lf 127005875364007) (lf 891817741928415288) (lf 127005875364007) (lf 127005875364007)) (node (lf 16577650899) (lf 8117513229723985657876) (lf 16577650899) (lf 16577650899)) (lf 3219847) (lf 116560447045686))) (node (node (node (lf 1105927) (lf 666609717040283660) (lf 1105927) (lf 1105927)) (node (lf 12416606357) (lf 134153237332072) (lf 12416606357) (lf 12416606357)) (node (lf 1990891) (lf 882798990016774186) (lf 1990891) (lf 1990891)) (lf 3293509)) (node (node (lf 11745239183) (lf 122605479460884) (lf 11745239183) (lf 11745239183)) (node (lf 1468229559387742214) (lf 8117477194329896861704) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16175194347) (lf 9002902918560800620594) (lf 16175194347) (lf 16175194347)) (lf 3195253)) (node (node (lf 1543675913) (lf 882810541734133802) (lf 1543675913) (lf 1543675913)) (node (lf 12470512453668972421138) (lf 882786895388770324) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 16577880247) (lf 95668786282536)) (node (node (lf 57727112241161) (lf 1004413780731969604) (lf 57727112241161) (lf 57727112241161)) (node (lf 1794139) (lf 990885382684229668) (lf 1794139) (lf 1794139)) (lf 3457297) (lf 119860995244116))) (node (node (node (lf 13355835527) (lf 909832137485139980) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957911) (lf 6567707497755597504520) (lf 101717107957911) (lf 101717107957911)) (node (lf 134156258156740) (lf 9003074050948594499626) (lf 134156258156740) (lf 134156258156740)) (lf 3178833)) (node (node (lf 79724190736521) (lf 107758515421220) (lf 79724190736521) (lf 79724190736521)) (node (lf 128657491869899) (lf 666609713080860684) (lf 128657491869899) (lf 128657491869899)) (node (lf 13577312605488510992432) (lf 990899677141106756) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3506557)) (node (node (lf 1319055) (lf 114362027737136) (lf 1319055) (lf 1319055)) (node (lf 51132995624981) (lf 8707628896098669903892) (lf 51132995624981) (lf 51132995624981)) (lf 16846315739) (lf 123156577386536)) (node (node (lf 101166412513416) (lf 1099000917779185732) (lf 101166412513416) (lf 101166412513416)) (node (lf 9224371956933029609626) (lf 936849882931986468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490079) (lf 131956025983066)))) (node (node (node (node (lf 155655) (lf 105012487553032) (lf 155655) (lf 155655)) (node (lf 11142328842871013425166) (lf 111057654505546) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 778327) (lf 120953259130916) (lf 778327) (lf 778327)) (lf 3244337)) (node (node (lf 5033517067) (lf 1004396185324437524) (lf 5033517067) (lf 5033517067)) (node (lf 136901614297257) (lf 6789149491433807593480) (lf 136901614297257) (lf 136901614297257)) (node (lf 13282196226605860028456) (lf 990899676335603760) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3318163)) (node (node (lf 14161191059) (lf 134148203995172) (lf 14161191059) (lf 14161191059)) (node (lf 8191291231262545068174) (lf 9002776796880513089548) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880275) (lf 8117513262709334491216) (lf 16577880275) (lf 16577880275)) (lf 7895990169053459496976)) (node (node (lf 30239724216359) (lf 945860937054306354) (lf 30239724216359) (lf 30239724216359)) (node (lf 16443416773) (lf 8707754996888236507156) (lf 16443416773) (lf 16443416773)) (lf 2023647) (lf 7822347324439237607470))) (node (node (node (lf 2483134469) (lf 936823495659749384) (lf 2483134469) (lf 2483134469)) (node (lf 7583703057) (lf 1062964968028889170) (lf 7583703057) (lf 7583703057)) (node (lf 843877) (lf 828753597881057318) (lf 843877) (lf 843877)) (lf 3350935)) (node (node (lf 79174300680324) (lf 1004413777510744084) (lf 79174300680324) (lf 79174300680324)) (node (lf 125908377182341) (lf 74773770403848) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224444023324234301610) (lf 990907372917112880) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3228009)) (node (node (lf 450583) (lf 1004423674323501094) (lf 450583) (lf 450583)) (node (lf 123159329751184) (lf 8117504218126684389388) (lf 123159329751184) (lf 123159329751184)) (lf 8121147495) (lf 113259361976336)) (node (node (lf 1035923583082487942) (lf 945860937456959544) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118211661586583) (lf 990873288862040084) (lf 118211661586583) (lf 118211661586583)) (lf 3318163) (lf 9150539923744552026166))) (node (node (node (lf 4764803079) (lf 860278797688422412) (lf 4764803079) (lf 4764803079)) (node (lf 16443138197) (lf 1099008059235991647) (lf 16443138197) (lf 16443138197)) (node (lf 7852597349) (lf 93465468076074) (lf 7852597349) (lf 7852597349)) (lf 3260743)) (node (node (lf 11745222791) (lf 1098983322371915796) (lf 11745222791) (lf 11745222791)) (node (lf 126458200178887) (lf 936823496263729160) (lf 126458200178887) (lf 126458200178887)) (node (lf 16040943823) (lf 8707854092572713254962) (lf 16040943823) (lf 16040943823)) (lf 3252619)) (node (node (lf 153935386165256) (lf 105014769811498) (lf 153935386165256) (lf 153935386165256)) (node (lf 120410819158163) (lf 945837291111481364) (lf 120410819158163) (lf 120410819158163)) (lf 2039929) (lf 7896026211044618059816)) (node (node (lf 31338833158153) (lf 945863680263340100) (lf 31338833158153) (lf 31338833158153)) (node (lf 121510733439179) (lf 101158828245028) (lf 121510733439179) (lf 121510733439179)) (lf 3424537) (lf 119861129461846))) (node (node (node (lf 7305658333200028598407) (lf 990896930777956364) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135801968418983) (lf 7674512142180183867400) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047274567) (lf 97863514603568) (lf 7047274567) (lf 7047274567)) (lf 3162451)) (node (node (lf 114908697043081) (lf 122608834625572) (lf 114908697043081) (lf 114908697043081)) (node (lf 1053962173398212746) (lf 7453151215494289850380) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 141303419347153) (lf 8707773038774536716358) (lf 141303419347153) (lf 141303419347153)) (lf 3408255)) (node (node (lf 1269903) (lf 122609640030256) (lf 1269903) (lf 1269903)) (node (lf 64327672045637) (lf 891794094777827348) (lf 64327672045637) (lf 64327672045637)) (lf 208914994790492) (lf 8265096200508301541416)) (node (node (lf 1342130966160039946) (lf 945864786217418822) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 6241869909) (lf 990899676335603748) (lf 6241869909) (lf 6241869909)) (lf 3227941) (lf 8265096221399022469198)))) (node (node (node (node (lf 1138821) (lf 860280996443275272) (lf 1138821) (lf 1138821)) (node (lf 131403384938639) (lf 1099000918181838922) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827031) (lf 134148204068900) (lf 1827031) (lf 1827031)) (lf 3227955)) (node (node (lf 13624254603) (lf 860285395295158292) (lf 13624254603) (lf 13624254603)) (node (lf 2572338) (lf 765686706665242632) (lf 2572338) (lf 2572338)) (node (lf 7315742763) (lf 936857579513495600) (lf 7315742763) (lf 7315742763)) (lf 3473761)) (node (node (lf 14161240211) (lf 860288695038050342) (lf 14161240211) (lf 14161240211)) (node (lf 1712209) (lf 936825693676109836) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 8707854109065387671632) (lf 16309182643) (lf 16309182643)) (lf 100065222246416)) (node (node (lf 10847144907794660253702) (lf 97863514972210) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 121510330671253) (lf 8117477200926966628372) (lf 121510330671253) (lf 121510330671253)) (lf 9445859000902036996286) (lf 8855392014166615818286))) (node (node (node (lf 4630814725) (lf 1004423672310235144) (lf 4630814725) (lf 4630814725)) (node (lf 7717937171) (lf 120953259155548) (lf 7717937171) (lf 7717937171)) (node (lf 942183) (lf 990883184466690086) (lf 942183) (lf 942183)) (lf 3473729)) (node (node (lf 5301739535) (lf 945860935041040404) (lf 5301739535) (lf 5301739535)) (node (lf 125358554259588) (lf 7674674271766769500168) (lf 125358554259588) (lf 125358554259588)) (node (lf 16175177957) (lf 120953259130928) (lf 16175177957) (lf 16175177957)) (lf 3244397)) (node (node (lf 5838659591) (lf 1062940778773078054) (lf 5838659591) (lf 5838659591)) (node (lf 131956429430928) (lf 9002956940865608237068) (lf 131956429430928) (lf 131956429430928)) (lf 7986798679) (lf 136349106503696)) (node (node (lf 26940786663461) (lf 1062954527768805432) (lf 26940786663461) (lf 26940786663461)) (node (lf 16711950551) (lf 1098959680724336660) (lf 16711950551) (lf 16711950551)) (lf 3293449) (lf 1753174))) (node (node (node (lf 4764917767) (lf 76972189679628) (lf 4764917767) (lf 4764917767)) (node (lf 2007189) (lf 7748263089678137262088) (lf 2007189) (lf 2007189)) (node (lf 7315693637) (lf 7748515309948968140842) (lf 7315693637) (lf 7315693637)) (lf 3195211)) (node (node (lf 1187857) (lf 122606686879780) (lf 1187857) (lf 1187857)) (node (lf 1035945575865442438) (lf 8707809033486695284744) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040714415) (lf 936849884542795832) (lf 16040714415) (lf 16040714415)) (lf 3506553)) (node (node (lf 119857170497674) (lf 105015708942384) (lf 119857170497674) (lf 119857170497674)) (node (lf 1089990970954121427) (lf 1098959680723779604) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 1693419988264583224) (lf 1376296)) (node (node (lf 57728186064937) (lf 1004423676336767044) (lf 57728186064937) (lf 57728186064937)) (node (lf 121510733373595) (lf 114354578391076) (lf 121510733373595) (lf 121510733373595)) (lf 3391773) (lf 131956428636256))) (node (node (node (lf 92918464454791) (lf 76972794044428) (lf 92918464454791) (lf 92918464454791)) (node (lf 9076653869361651826838) (lf 9002677715489687502856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16040911015) (lf 891813885987192880) (lf 16040911015) (lf 16040911015)) (lf 3293523)) (node (node (lf 7674566190327676371080) (lf 115461539381284) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 61028197556295) (lf 8707529812508821061644) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153054011731837136) (lf 1062958370959196230) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3539327)) (node (node (lf 1564823) (lf 12818645040) (lf 1564823) (lf 1564823)) (node (lf 14832804051) (lf 990873288056373268) (lf 14832804051) (lf 14832804051)) (lf 208914994790492) (lf 100067235512366)) (node (node (lf 128654538793098) (lf 1004423676470984774) (lf 128654538793098) (lf 128654538793098)) (node (lf 794717) (lf 1062958370958917668) (lf 794717) (lf 794717)) (lf 3162407) (lf 9150593983432754987092)))) (node (node (node (node (lf 1204363) (lf 860288693024784392) (lf 1204363) (lf 1204363)) (node (lf 1071961176664227982) (lf 114356189388880) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 193520556818524) (lf 828753594659766310) (lf 193520556818524) (lf 193520556818524)) (lf 3424567)) (node (node (lf 13624369291) (lf 882810540257738772) (lf 13624369291) (lf 13624369291)) (node (lf 2621496) (lf 801715503818473480) (lf 2621496) (lf 2621496)) (node (lf 16846266603) (lf 1098987168514752560) (lf 16846266603) (lf 16846266603)) (lf 3162467)) (node (node (lf 172051) (lf 1004410480183771174) (lf 172051) (lf 172051)) (node (lf 62128917192721) (lf 1062926485121531916) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724918087124272316500) (lf 990907373722501202) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 8264961079325340647440)) (node (node (lf 127005338443943) (lf 1098976173398679602) (lf 127005338443943) (lf 127005338443943)) (node (lf 12618104422856248672326) (lf 8117504222524730900500) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 141303889133792) (lf 1490998))) (node (node (node (lf 10000375941) (lf 1062924286098661384) (lf 10000375941) (lf 10000375941)) (node (lf 16308920467) (lf 1099000919389798492) (lf 16308920467) (lf 16308920467)) (node (lf 1925349) (lf 1098969576328986662) (lf 1925349) (lf 1925349)) (lf 3178821)) (node (node (lf 5301985295) (lf 990873288258060308) (lf 5301985295) (lf 5301985295)) (node (lf 56630687883271) (lf 8117450172732132589576) (lf 56630687883271) (lf 56630687883271)) (node (lf 7584210991) (lf 134148204068912) (lf 7584210991) (lf 7584210991)) (lf 3375473)) (node (node (lf 12282159239) (lf 105014769352746) (lf 12282159239) (lf 12282159239)) (node (lf 12470512453668972429395) (lf 1062926485121990668) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 16712130791) (lf 8855391997673941401616)) (node (node (lf 31339370061863) (lf 891820484734795844) (lf 31339370061863) (lf 31339370061863)) (node (lf 136354475983060) (lf 990883183660941348) (lf 136354475983060) (lf 136354475983060)) (lf 3293453) (lf 2031736))) (node (node (node (lf 10134560903) (lf 882782499154460684) (lf 10134560903) (lf 10134560903)) (node (lf 11437233557518980268054) (lf 9002641686692668473352) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 6778560549) (lf 8117504234619358806058) (lf 6778560549) (lf 6778560549)) (lf 3342667)) (node (node (lf 44533509398541) (lf 105015306240036) (lf 44533509398541) (lf 44533509398541)) (node (lf 1486246156383641610) (lf 9003001974662858768392) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 62129722695761) (lf 936856481612562500) (lf 62129722695761) (lf 62129722695761)) (lf 3375485)) (node (node (lf 19059671052) (lf 108858027065392) (lf 19059671052) (lf 19059671052)) (node (lf 1089990970954113170) (lf 9002758786880050085908) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 17249018101) (lf 131952670539816)) (node (node (lf 101166412513416) (lf 1062957277017636932) (lf 101166412513416) (lf 101166412513416)) (node (lf 138003407790235) (lf 129749620228132) (lf 138003407790235) (lf 138003407790235)) (lf 3359007) (lf 119860995244116))) (node (node (node (lf 92368641532038) (lf 1098983321835044876) (lf 92368641532038) (lf 92368641532038)) (node (lf 466999) (lf 882780298319003656) (lf 466999) (lf 466999)) (node (lf 1108016365720617126) (lf 990893079265738800) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424599)) (node (node (lf 936836693155217544) (lf 120952655151140) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 114912858300615) (lf 882782497342259212) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679251) (lf 8117504252211544850506) (lf 7852679251) (lf 7852679251)) (lf 7822176171160722800656)) (node (node (lf 15100813457) (lf 134153237332016) (lf 15100813457) (lf 15100813457)) (node (lf 121510330785989) (lf 7748434233061047418900) (lf 121510330785989) (lf 121510330785989)) (lf 2105591) (lf 1425454)) (node (node (lf 1941645) (lf 1062958370959122502) (lf 1941645) (lf 1941645)) (node (lf 123160135155924) (lf 945870276460675108) (lf 123160135155924) (lf 123160135155924)) (lf 3195179) (lf 12818571300))))) (node (node (node (node (node (lf 90117) (lf 630578720997998600) (lf 90117) (lf 90117)) (node (lf 25841409253391) (lf 1004418179181199434) (lf 25841409253391) (lf 25841409253391)) (node (lf 1826911) (lf 115455700910116) (lf 1826911) (lf 1826911)) (lf 3457327)) (node (node (lf 5033271307) (lf 747678908379611156) (lf 5033271307) (lf 5033271307)) (node (lf 8120639529) (lf 74773770305544) (lf 8120639529) (lf 8120639529)) (node (lf 13282160193960349040680) (lf 909834881834975280) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440987)) (node (node (lf 10134659219) (lf 129755190755364) (lf 10134659219) (lf 10134659219)) (node (lf 131405532717255) (lf 1062926485121433612) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 8707854105766852788298) (lf 16846332147) (lf 16846332147)) (lf 95667175669776)) (node (node (lf 1315106069458231300) (lf 891817741525762098) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 14832804037) (lf 9002893894868871446548) (lf 14832804037) (lf 14832804037)) (lf 2056431) (lf 117659421818926))) (node (node (node (lf 2483101701) (lf 891787499385962504) (lf 2483101701) (lf 2483101701)) (node (lf 62125695688721) (lf 115455701016658) (lf 62125695688721) (lf 62125695688721)) (node (lf 17248821457) (lf 1062940778772693030) (lf 17248821457) (lf 17248821457)) (lf 3440955)) (node (node (lf 1206973497100812292) (lf 1004411578487455764) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 178127595151364) (lf 936823494652854280) (lf 178127595151364) (lf 178127595151364)) (node (lf 16846250187) (lf 990906273405468720) (lf 16846250187) (lf 16846250187)) (lf 3342691)) (node (node (lf 116558232961156) (lf 1004418176765280294) (lf 116558232961156) (lf 116558232961156)) (node (lf 132505178595473) (lf 882782499758440460) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443547861) (lf 1098999263142936668) (lf 16443547861) (lf 16443547861)) (lf 123154966773776)) (node (node (lf 127005875298439) (lf 891813887665029176) (lf 127005875298439) (lf 127005875298439)) (node (lf 14430134423) (lf 945837292588253204) (lf 14430134423) (lf 14430134423)) (lf 3260675) (lf 117659958689846))) (node (node (node (lf 1006706695) (lf 1004384090159480844) (lf 1006706695) (lf 1006706695)) (node (lf 16443187379) (lf 134148204068959) (lf 16443187379) (lf 16443187379)) (node (lf 133056612319460) (lf 891806189405732906) (lf 133056612319460) (lf 133056612319460)) (lf 3342661)) (node (node (lf 13892722831) (lf 1062954525352886292) (lf 13892722831) (lf 13892722831)) (node (lf 12027736550504854511622) (lf 909801898499457032) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16175194343) (lf 9002920932959310135346) (lf 16175194343) (lf 16175194343)) (lf 3277173)) (node (node (lf 3825377289) (lf 1004411579963850794) (lf 3825377289) (lf 3825377289)) (node (lf 120410953392339) (lf 891794094777729044) (lf 120410953392339) (lf 120410953392339)) (lf 16577781975) (lf 95668786282536)) (node (node (lf 31339370061861) (lf 936856487451033668) (lf 31339370061861) (lf 31339370061861)) (node (lf 51133398278219) (lf 93465468026916) (lf 51133398278219) (lf 51133398278219)) (lf 3490065) (lf 123159530176596))) (node (node (node (lf 11208417415) (lf 936825694683004940) (lf 11208417415) (lf 11208417415)) (node (lf 101717107859607) (lf 6789068426640514777096) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892455) (lf 882803388063301680) (lf 1892455) (lf 1892455)) (lf 3244369)) (node (node (lf 114908697059469) (lf 122608700391460) (lf 114908697059469) (lf 114908697059469)) (node (lf 119860593516682) (lf 666609713886167052) (lf 119860593516682) (lf 119860593516682)) (node (lf 13577312605488510795824) (lf 9003002007648207601732) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3539325)) (node (node (lf 1564833) (lf 114355585286192) (lf 1564833) (lf 1564833)) (node (lf 64327135158341) (lf 9002776801278559600660) (lf 64327135158341) (lf 64327135158341)) (lf 16846250203) (lf 131952670539816)) (node (node (lf 12349415560) (lf 1004413780866187334) (lf 12349415560) (lf 12349415560)) (node (lf 9224371956382669815962) (lf 990893079265738788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522847) (lf 131956428636256)))) (node (node (node (node (lf 155659) (lf 74773166325768) (lf 155659) (lf 155659)) (node (lf 11142328842320922066958) (lf 122609103339594) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 778319) (lf 1062970465587003428) (lf 778319) (lf 778319)) (lf 3309873)) (node (node (lf 9597722763) (lf 105013292957716) (lf 9597722763) (lf 9597722763)) (node (lf 16711622825) (lf 8117315064743311228936) (lf 16711622825) (lf 16711622825)) (node (lf 1925227) (lf 107759119401008) (lf 1925227) (lf 1925227)) (lf 3375457)) (node (node (lf 12013723795) (lf 105014500917286) (lf 12013723795) (lf 12013723795)) (node (lf 8781650092566125297806) (lf 828739301008605196) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 8707809073069113884752) (lf 16577880243) (lf 16577880243)) (lf 8264925050528321617936)) (node (node (lf 56628003266567) (lf 990889780932476978) (lf 56628003266567) (lf 56628003266567)) (node (lf 14295802005) (lf 9002902902068126203924) (lf 14295802005) (lf 14295802005)) (lf 2023615) (lf 7896134300734210031662))) (node (node (node (lf 4630618117) (lf 945830694914506760) (lf 4630618117) (lf 4630618117)) (node (lf 11216124826914795094032) (lf 1098993770618060882) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 876645) (lf 9002920926362240368678) (lf 876645) (lf 876645)) (lf 3375425)) (node (node (lf 1171471) (lf 936853735786283028) (lf 1171471) (lf 1171471)) (node (lf 15302557893) (lf 1062924286098276360) (lf 15302557893) (lf 15302557893)) (node (lf 1941613) (lf 115455700910128) (lf 1941613) (lf 1941613)) (lf 3309929)) (node (node (lf 712727) (lf 105014501376038) (lf 712727) (lf 712727)) (node (lf 131955422773392) (lf 8117513225325939146764) (lf 131955422773392) (lf 131955422773392)) (lf 8121147479) (lf 119856431841296)) (node (node (lf 1035927981128999046) (lf 945857083193573432) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 9076798001593970114710) (lf 8707854076080038838292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326211) (lf 8855446061760190873654))) (node (node (node (lf 2617368583) (lf 1004393985764278284) (lf 2617368583) (lf 2617368583)) (node (lf 1515669) (lf 5460866824533992112136) (lf 1515669) (lf 1515669)) (node (lf 7047258181) (lf 1062942977795948586) (lf 7047258181) (lf 7047258181)) (lf 3293511)) (node (node (lf 13892706439) (lf 1098959680724262932) (lf 13892706439) (lf 13892706439)) (node (lf 117661570228358) (lf 9002947931467330224136) (lf 117661570228358) (lf 117661570228358)) (node (lf 16040943791) (lf 9003001997752602951730) (lf 16040943791) (lf 16040943791)) (lf 3375481)) (node (node (lf 153935386148872) (lf 1062954526829281322) (lf 153935386148872) (lf 153935386148872)) (node (lf 133605361377491) (lf 990873288056274964) (lf 133605361377491) (lf 133605361377491)) (lf 66528440393833) (lf 8264961092519480180776)) (node (node (lf 57728185999397) (lf 1004418178778546244) (lf 57728185999397) (lf 57728185999397)) (node (lf 138003542139091) (lf 107756703318052) (lf 138003542139091) (lf 138003542139091)) (lf 3490073) (lf 123159932829786))) (node (node (node (lf 1122313) (lf 990868890211549196) (lf 1122313) (lf 1122313)) (node (lf 7010591510958326464662) (lf 8117233999950018412552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047274535) (lf 1062947375842476080) (lf 7047274535) (lf 7047274535)) (lf 3195219)) (node (node (lf 114909770817677) (lf 111063492804644) (lf 114909770817677) (lf 114909770817677)) (node (lf 1695823) (lf 7674512144379207122956) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837136) (lf 8117504250012521594950) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3441023)) (node (node (lf 1564827) (lf 120959097602096) (lf 1564827) (lf 1564827)) (node (lf 51132995510293) (lf 909808493555744788) (lf 51132995510293) (lf 51132995510293)) (lf 25502318700) (lf 8855392010868080934952)) (node (node (lf 11745452171) (lf 1004418178912763974) (lf 11745452171) (lf 11745452171)) (node (lf 761947) (lf 107759119400996) (lf 761947) (lf 761947)) (lf 3260709) (lf 8265105228598277226574)))) (node (node (node (node (lf 1204357) (lf 105012487651336) (lf 1204357) (lf 1204357)) (node (lf 855780147877691534) (lf 945870277333106768) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1827023) (lf 1099008059235991588) (lf 1827023) (lf 1827023)) (lf 3309875)) (node (node (lf 11476787339) (lf 801722103908155412) (lf 11476787339) (lf 11476787339)) (node (lf 2572330) (lf 8117333079141820743688) (lf 2572330) (lf 2572330)) (node (lf 7449960523) (lf 990900775847247920) (lf 7449960523) (lf 7449960523)) (lf 3490145)) (node (node (lf 14161436819) (lf 1004403883113906214) (lf 14161436819) (lf 14161436819)) (node (lf 62128917192783) (lf 945832893065068556) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056519836713138) (lf 9003002014245277368400) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 100065222246416)) (node (node (lf 10847144912192706764806) (lf 122607492726834) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 134704470204565) (lf 8707773011286746021908) (lf 134704470204565) (lf 134704470204565)) (lf 17249018097) (lf 8855446057362144362542))) (node (node (node (lf 9463472261) (lf 105012488110088) (lf 9463472261) (lf 9463472261)) (node (lf 1378164161762451474) (lf 122610311299164) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 942187) (lf 8707854085975643488294) (lf 942187) (lf 942187)) (lf 3506497)) (node (node (lf 5301723147) (lf 945837291984273428) (lf 5301723147) (lf 5301723147)) (node (lf 125358554259588) (lf 8117396129536604045320) (lf 125358554259588) (lf 125358554259588)) (node (lf 131957302051044) (lf 1062970465587003440) (lf 131957302051044) (lf 131957302051044)) (lf 3342701)) (node (node (lf 5838921751) (lf 1098983323579875366) (lf 5838921751) (lf 5838921751)) (node (lf 1728595) (lf 990868890815528972) (lf 1728595) (lf 1728595)) (lf 7986798647) (lf 8265069165716397735952)) (node (node (lf 31338833174565) (lf 1098983324787834936) (lf 31338833174565) (lf 31338833174565)) (node (lf 16711950549) (lf 9003074038853966594068) (lf 16711950549) (lf 16711950549)) (lf 3326217) (lf 1785946))) (node (node (node (lf 4765048839) (lf 860285394758287372) (lf 4765048839) (lf 4765048839)) (node (lf 134152768077972) (lf 8117197971152999383048) (lf 134152768077972) (lf 134152768077972)) (node (lf 7315693605) (lf 9002893906963499352106) (lf 7315693605) (lf 7315693605)) (lf 3244363)) (node (node (lf 9346855575561) (lf 105014769303588) (lf 9346855575561) (lf 9346855575561)) (node (lf 58829979639883) (lf 9002956938666584981512) (lf 58829979639883) (lf 58829979639883)) (node (lf 8855513644349823500462) (lf 9002947957855609290808) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539321)) (node (node (lf 6241296397) (lf 107764957872176) (lf 6241296397) (lf 6241296397)) (node (lf 981902380739747986) (lf 747678905225494548) (lf 981902380739747986) (lf 981902380739747986)) (lf 1693419988264484920) (lf 113260972589096)) (node (node (lf 57727649128457) (lf 107764958167108) (lf 57727649128457) (lf 57727649128457)) (node (lf 138003407855819) (lf 115454224236580) (lf 138003407855819) (lf 138003407855819)) (lf 3440925) (lf 136355548954736))) (node (node (node (lf 92918464454789) (lf 122604942589964) (lf 92918464454789) (lf 92918464454789)) (node (lf 9076653868811560468630) (lf 747672307484622856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577781959) (lf 909828284765110320) (lf 16577781959) (lf 16577781959)) (lf 3342675)) (node (node (lf 936828446616682632) (lf 115455096930340) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 43435743043599) (lf 9002677717688710758412) (lf 43435743043599) (lf 43435743043599)) (node (lf 140753663541456) (lf 1098987168515031110) (lf 140753663541456) (lf 140753663541456)) (lf 6420223621556246741008)) (node (node (lf 1564815) (lf 6980100144) (lf 1564815) (lf 1564815)) (node (lf 14295916741) (lf 81370840170516) (lf 14295916741) (lf 14295916741)) (lf 974959) (lf 7822239238048180518958)) (node (node (lf 1400973) (lf 108864469794886) (lf 1400973) (lf 1400973)) (node (lf 761941) (lf 990902974870536228) (lf 761941) (lf 761941)) (lf 3211559) (lf 8265123247394833252438)))) (node (node (node (node (lf 80273610948740) (lf 828737104602660872) (lf 80273610948740) (lf 80273610948740)) (node (lf 8781505959233624260750) (lf 1062963868517261392) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 193520556818512) (lf 882796790993518630) (lf 193520556818512) (lf 193520556818512)) (lf 3506487)) (node (node (lf 13624500363) (lf 882786897200971796) (lf 13624500363) (lf 13624500363)) (node (lf 2621488) (lf 828737101985349640) (lf 2621488) (lf 2621488)) (node (lf 15906726091) (lf 990902974870536240) (lf 15906726091) (lf 15906726091)) (lf 3195235)) (node (node (lf 5704425491) (lf 891817740720455718) (lf 5704425491) (lf 5704425491)) (node (lf 1513271053890756686) (lf 1098955282677366796) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16712114419) (lf 8707854110164899299410) (lf 16712114419) (lf 16712114419)) (lf 8855256889685120040976)) (node (node (lf 100616656707719) (lf 1099000916571226162) (lf 100616656707719) (lf 100616656707719)) (node (lf 12618104422856248672278) (lf 936830093333495828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162371) (lf 116560447045686))) (node (node (node (lf 13221601413) (lf 1098983321566609416) (lf 13221601413) (lf 13221601413)) (node (lf 133602945163411) (lf 129755190755432) (lf 133602945163411) (lf 133602945163411)) (node (lf 1990885) (lf 9003074048749571244070) (lf 1990885) (lf 1990885)) (lf 3195205)) (node (node (lf 81605370723237347941498886) (lf 1004423673115541524) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1468229559387799623) (lf 882780300735184904) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 7449927727) (lf 1099008059235991600) (lf 7449927727) (lf 7449927727)) (lf 3457393)) (node (node (lf 14429642887) (lf 93464864096298) (lf 14429642887) (lf 14429642887)) (node (lf 12470404365078758055954) (lf 1098955282677825548) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 16712130775) (lf 8855446040869469945872)) (node (node (lf 26940786663433) (lf 1004411581708681284) (lf 26940786663433) (lf 26940786663433)) (node (lf 16644751572) (lf 91266444738596) (lf 16644751572) (lf 16644751572)) (lf 3326221) (lf 116562057658446))) (node (node (node (lf 11208302727) (lf 891817738975625228) (lf 11208302727) (lf 11208302727)) (node (lf 11437512781245968695318) (lf 666607514057605128) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16443613413) (lf 8117513241818613563434) (lf 16443613413) (lf 16443613413)) (lf 3359055)) (node (node (lf 44533509398537) (lf 97862910623780) (lf 44533509398537) (lf 44533509398537)) (node (lf 1486246157188947978) (lf 1062924286098735112) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 62129722695729) (lf 8707800059272789360708) (lf 62129722695729) (lf 62129722695729)) (lf 3391869)) (node (node (lf 157236471185422) (lf 122608834625584) (lf 157236471185422) (lf 157236471185422)) (node (lf 1744981) (lf 765693303735009300) (lf 1744981) (lf 1744981)) (lf 16712114361) (lf 113260972589096)) (node (node (lf 12349415590) (lf 1062957271447494724) (lf 12349415590) (lf 12349415590)) (node (lf 9224371956933029675210) (lf 134148203610148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3408159) (lf 123159530176596))) (node (node (node (lf 92368641532036) (lf 105013292859412) (lf 92368641532036) (lf 92368641532036)) (node (lf 8120639543) (lf 909801896485879816) (lf 8120639543) (lf 8120639543)) (node (lf 66527500754985) (lf 101162049536048) (lf 66527500754985) (lf 66527500754985)) (lf 3473751)) (node (node (lf 1204243) (lf 122610311200804) (lf 1204243) (lf 1204243)) (node (lf 131405666967755) (lf 936825693676011532) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679219) (lf 9002947967751213940810) (lf 7852679219) (lf 7852679219)) (lf 8264898028930557345808)) (node (node (lf 15033704592) (lf 134148203995184) (lf 15033704592) (lf 15033704592)) (node (lf 134705007206611) (lf 9002812830075578630164) (lf 134705007206611) (lf 134705007206611)) (lf 2105583) (lf 123156980039726)) (node (node (lf 15839084684) (lf 1098987173548294214) (lf 15839084684) (lf 15839084684)) (node (lf 123160135155924) (lf 990906273405468708) (lf 123160135155924) (lf 123160135155924)) (lf 3309867) (lf 12818571312))))) (node (node (node (node (node (lf 155653) (lf 666607518017028104) (lf 155653) (lf 155653)) (node (lf 61026049777679) (lf 990902975072010314) (lf 61026049777679) (lf 61026049777679)) (node (lf 794719) (lf 1062964968028782628) (lf 794719) (lf 794719)) (lf 3178801)) (node (node (lf 2885804043) (lf 1004393986301149204) (lf 2885804043) (lf 2885804043)) (node (lf 12416639145) (lf 1062924286098178056) (lf 12416639145) (lf 12416639145)) (node (lf 13282196222757368004648) (lf 936856480001851440) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3490139)) (node (node (lf 10403094675) (lf 129749620613156) (lf 10403094675) (lf 10403094675)) (node (lf 113813078204559) (lf 9002758782482003574796) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 9003002010946742485066) (lf 16443662547) (lf 16443662547)) (lf 95667175669776)) (node (node (lf 160535408844804) (lf 1004411580500721714) (lf 160535408844804) (lf 160535408844804)) (node (lf 16443482325) (lf 7674737328758622568468) (lf 16443482325) (lf 16443482325)) (lf 2056383) (lf 123156980039726))) (node (node (node (lf 4630585349) (lf 1004411577682149384) (lf 4630585349) (lf 4630585349)) (node (lf 3288670225) (lf 122609640210514) (lf 3288670225) (lf 3288670225)) (node (lf 15101206689) (lf 1098969576328527910) (lf 15101206689) (lf 15101206689)) (lf 3506491)) (node (node (lf 9731940491) (lf 909832138022010900) (lf 9731940491) (lf 9731940491)) (node (lf 1459221260487139332) (lf 945830694041813000) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16846250155) (lf 114356189265968) (lf 16846250155) (lf 16846250155)) (lf 3178857)) (node (node (lf 1237015) (lf 990896932522786854) (lf 1237015) (lf 1237015)) (node (lf 132506252353681) (lf 8117477196528920117260) (lf 132506252353681) (lf 132506252353681)) (node (lf 1117027414004498644) (lf 9003074078436385194076) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 131951059927056)) (node (node (lf 819750800968704134) (lf 1004411580903374904) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16577650887) (lf 8707809040083765051412) (lf 16577650887) (lf 16577650887)) (lf 3285391) (lf 123157516910646))) (node (node (node (lf 1543577607) (lf 105012755988492) (lf 1543577607) (lf 1543577607)) (node (lf 1466517) (lf 134155384815720) (lf 1466517) (lf 1466517)) (node (lf 1876069) (lf 945849385739485226) (lf 1876069) (lf 1876069)) (lf 3162439)) (node (node (lf 11745222795) (lf 1062930883168428052) (lf 11745222795) (lf 11745222795)) (node (lf 127008023109831) (lf 8707773004689676255240) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194319) (lf 9002947954557074407474) (lf 16175194319) (lf 16175194319)) (lf 3309941)) (node (node (lf 153935386165268) (lf 990896932791222314) (lf 153935386165268) (lf 153935386165268)) (node (lf 133605092925651) (lf 909808493555646484) (lf 133605092925651) (lf 133605092925651)) (lf 16577781943) (lf 8855220874082240544808)) (node (node (lf 26940786647049) (lf 936856481008582724) (lf 26940786647049) (lf 26940786647049)) (node (lf 1558297154291458130) (lf 1062942977795899428) (lf 1558297154291458130) (lf 1558297154291458130)) (lf 3375385) (lf 131955623329876))) (node (node (node (lf 13355901063) (lf 945860934504169484) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669479) (lf 7305577260705321746440) (lf 135802102669479) (lf 135802102669479)) (node (lf 7449944167) (lf 936846584397054000) (lf 7449944167) (lf 7449944167)) (lf 3293521)) (node (node (lf 114908697059465) (lf 108864469516324) (lf 114908697059465) (lf 114908697059465)) (node (lf 128656686538890) (lf 7231790286609372577804) (lf 128656686538890) (lf 128656686538890)) (node (lf 13577312605488242360368) (lf 1062957271447568452) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3359103)) (node (node (lf 1826977) (lf 115461539381296) (lf 1826977) (lf 1826977)) (node (lf 46734814781461) (lf 828743699055116308) (lf 46734814781461) (lf 46734814781461)) (lf 138004951548122) (lf 136350717116456)) (node (node (lf 1400875) (lf 936857580520210502) (lf 1400875) (lf 1400875)) (node (lf 1810525) (lf 101162049536036) (lf 1810525) (lf 1810525)) (lf 3178789) (lf 136354475212896)))) (node (node (node (node (lf 1161938600137375748) (lf 860278797419986952) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 96218744414351) (lf 1062960575552520266) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843423) (lf 1098999263142838308) (lf 1843423) (lf 1843423)) (lf 3162419)) (node (node (lf 10403029131) (lf 81370236190740) (lf 10403029131) (lf 10403029131)) (node (lf 136351858475176) (lf 747672311913824264) (lf 136351858475176) (lf 136351858475176)) (node (lf 7449976939) (lf 1062957271447273520) (lf 7449976939) (lf 7449976939)) (lf 3408225)) (node (node (lf 14161207443) (lf 860285396503117862) (lf 14161207443) (lf 14161207443)) (node (lf 8781650092566125265038) (lf 882782497342357516) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315731) (lf 9002956978249003581520) (lf 16846315731) (lf 16846315731)) (lf 8855220860888101011472)) (node (node (lf 10846928735012546469894) (lf 1004423675128807474) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 16443416725) (lf 7674755343157132083220) (lf 16443416725) (lf 16443416725)) (lf 1958111) (lf 8265069182209072152622))) (node (node (node (lf 2483200005) (lf 1004418174752014344) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 1099000918718709842) (lf 1466419) (lf 1466419)) (node (lf 942181) (lf 8117504232420335550502) (lf 942181) (lf 942181)) (lf 3408193)) (node (node (lf 1140973579) (lf 936830092729516052) (lf 1140973579) (lf 1140973579)) (node (lf 14228693124) (lf 1098953083654111240) (lf 14228693124) (lf 14228693124)) (node (lf 1639371844329750628) (lf 1062964968028782640) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342697)) (node (node (lf 3691175955) (lf 91266445205542) (lf 3691175955) (lf 3691175955)) (node (lf 1080987069898670224) (lf 945832894541742092) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8121147447) (lf 123154966773776)) (node (node (lf 1035927981531652230) (lf 105015709335608) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15101255893) (lf 9003001981259928535060) (lf 15101255893) (lf 15101255893)) (lf 3457287) (lf 1687630))) (node (node (node (lf 4764852231) (lf 860280996711710732) (lf 4764852231) (lf 4764852231)) (node (lf 2007225) (lf 630578717038575624) (lf 2007225) (lf 2007225)) (node (lf 7047258149) (lf 1098971775351783466) (lf 7047258149) (lf 7047258149)) (lf 3342663)) (node (node (lf 13892968591) (lf 1099000914557960212) (lf 13892968591) (lf 13892968591)) (node (lf 126457663250566) (lf 8117513223126915891208) (lf 126457663250566) (lf 126457663250566)) (node (lf 16040911055) (lf 1098976173398753330) (lf 16040911055) (lf 16040911055)) (lf 3424633)) (node (node (lf 14698111123) (lf 1098983323848310826) (lf 14698111123) (lf 14698111123)) (node (lf 133605092909203) (lf 81370840072212) (lf 133605092909203) (lf 133605092909203)) (lf 66528440295481) (lf 8855256902879259574312)) (node (node (lf 57727112224777) (lf 990899682979577924) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510733439131) (lf 108856349163556) (lf 121510733439131) (lf 121510733439131)) (lf 3522841) (lf 131956025983066))) (node (node (node (lf 2751602697) (lf 1004423672578670604) (lf 2751602697) (lf 2751602697)) (node (lf 9076653869361651925158) (lf 666607518621007880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6912794663) (lf 1098976173398310960) (lf 6912794663) (lf 6912794663)) (lf 3227987)) (node (node (lf 114909770817673) (lf 114362027737124) (lf 114909770817673) (lf 114909770817673)) (node (lf 44535523139655) (lf 8117234002149041668108) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541484) (lf 990900776652734534) (lf 140753663541484) (lf 140753663541484)) (lf 3473791)) (node (node (lf 1826971) (lf 120952655151152) (lf 1826971) (lf 1826971)) (node (lf 64327672045589) (lf 936830091722620948) (lf 64327672045589) (lf 64327672045589)) (lf 25502318684) (lf 8855401018067335692328)) (node (node (lf 15772016811) (lf 990900782491205702) (lf 15772016811) (lf 15772016811)) (node (lf 6510321749) (lf 1062957271447273508) (lf 6510321749) (lf 6510321749)) (lf 3309861) (lf 8265123242996786741326)))) (node (node (node (node (lf 1138823) (lf 74773166424072) (lf 1138823) (lf 1138823)) (node (lf 1071961176664260774) (lf 990906273606893648) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1843297) (lf 765703199339659302) (lf 1843297) (lf 1843297)) (lf 3326259)) (node (node (lf 13624270987) (lf 1004400583371014164) (lf 13624270987) (lf 13624270987)) (node (lf 1564855) (lf 765686710423339016) (lf 1564855) (lf 1564855)) (node (lf 7181262891) (lf 108858631045168) (lf 7181262891) (lf 7181262891)) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 882810541465698342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 53331750412305) (lf 990868890009862156) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 1098992666073170000) (lf 2007157) (lf 2007157)) (lf 7822239221555506102288)) (node (node (lf 100617059377319) (lf 1062954527366152242) (lf 100617059377319) (lf 100617059377319)) (node (lf 9003002017000365523092) (lf 9002920916466635718676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249018081) (lf 9150593962542034059310))) (node (node (node (lf 10000343173) (lf 74773770788872) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 1062970465587028060) (lf 12282388627) (lf 12282388627)) (node (lf 1594336947366314084) (lf 9003001991155533185062) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3522881)) (node (node (lf 3154239495) (lf 1004418175557320724) (lf 3154239495) (lf 3154239495)) (node (lf 1630279) (lf 828737105206640648) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 1098999263142838320) (lf 1957999) (lf 1957999)) (lf 3211631)) (node (node (lf 12282159251) (lf 1098969576328912934) (lf 12282159251) (lf 12282159251)) (node (lf 50033618231379) (lf 8707854071681992327180) (lf 50033618231379) (lf 50033618231379)) (lf 7986667575) (lf 7896161305839299887120)) (node (node (lf 22542605918217) (lf 1098979471933562936) (lf 22542605918217) (lf 22542605918217)) (node (lf 136354475983060) (lf 91262686642212) (lf 136354475983060) (lf 136354475983060)) (lf 3178765) (lf 1835104))) (node (node (node (lf 79187223900077411688054791) (lf 860288693293219852) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1499191) (lf 630578721601978376) (lf 1499191) (lf 1499191)) (node (lf 7852564549) (lf 8707755008982864412714) (lf 7852564549) (lf 7852564549)) (lf 3260747)) (node (node (lf 26939175837705) (lf 12818186276) (lf 26939175837705) (lf 26939175837705)) (node (lf 1486246157188972619) (lf 990866691792273416) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1974385) (lf 990893080071340088) (lf 1974385) (lf 1974385)) (lf 3187075)) (node (node (lf 156136825323532) (lf 107758515421232) (lf 156136825323532) (lf 156136825323532)) (node (lf 1089988771796639890) (lf 8117315071340380995604) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16712130805) (lf 116559507521576)) (node (node (lf 57728185999369) (lf 107759119622212) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410684874907) (lf 120952453464100) (lf 120410684874907) (lf 120410684874907)) (lf 3490077) (lf 119860592590926))) (node (node (node (lf 79174032212100) (lf 1062954524816015372) (lf 79174032212100) (lf 79174032212100)) (node (lf 1515577) (lf 74770012209160) (lf 1515577) (lf 1515577)) (node (lf 16577781927) (lf 936849882931986480) (lf 16577781927) (lf 16577781927)) (lf 3359063)) (node (node (lf 936836693155233932) (lf 122609640030244) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 100949364644900102929465358) (lf 76969035464716) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663525072) (lf 9003074066341757288518) (lf 140753663525072) (lf 140753663525072)) (lf 92368640737296)) (node (node (lf 1826959) (lf 129755190755376) (lf 1826959) (lf 1826959)) (node (lf 16443416787) (lf 1062930883168043028) (lf 16443416787) (lf 16443416787)) (lf 210014640652382) (lf 8264961095818015064110)) (node (node (lf 1941675) (lf 108858631249990) (lf 1941675) (lf 1941675)) (node (lf 123709890978005) (lf 111057654333476) (lf 123709890978005) (lf 123709890978005)) (lf 3227943) (lf 9150666047623862812768)))) (node (node (node (node (lf 1089541) (lf 882810539452432392) (lf 1089541) (lf 1089541)) (node (lf 3288719401) (lf 990907373118521426) (lf 3288719401) (lf 3288719401)) (node (lf 15101305041) (lf 891803990382477350) (lf 15101305041) (lf 15101305041)) (lf 3522871)) (node (node (lf 7453250302387237781643) (lf 1004410478975811604) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 21475295280) (lf 882780298319101960) (lf 21475295280) (lf 21475295280)) (node (lf 15906726059) (lf 111057654333488) (lf 15906726059) (lf 15906726059)) (lf 3228003)) (node (node (lf 696341) (lf 1004411579695415334) (lf 696341) (lf 696341)) (node (lf 1513271052884099088) (lf 9002812825677532119052) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16443662549) (lf 9003002015344788996178) (lf 16443662549) (lf 16443662549)) (lf 9150404794865009737744)) (node (node (lf 127005875314855) (lf 882810542673657912) (lf 127005875314855) (lf 127005875314855)) (node (lf 12618104422856248573974) (lf 8707800032884510294036) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3187075) (lf 131953610063926))) (node (node (node (lf 13221666949) (lf 1098953083654496264) (lf 13221666949) (lf 13221666949)) (node (lf 133053122240658) (lf 129749620686943) (lf 133053122240658) (lf 133053122240658)) (node (lf 1925351) (lf 801734195516145706) (lf 1925351) (lf 1925351)) (lf 3227973)) (node (node (lf 9731956875) (lf 105013293416468) (lf 9731956875) (lf 9731956875)) (node (lf 1468220762757849094) (lf 8117459179931387346952) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 7449731119) (lf 9002839868166017318962) (lf 7449731119) (lf 7449731119)) (lf 3482023)) (node (node (lf 14429905047) (lf 860285396771553322) (lf 14429905047) (lf 14429905047)) (node (lf 12470512451469814947858) (lf 9003074034455920082956) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 16712130743) (lf 9150666003643397701648)) (node (node (lf 57727649128487) (lf 909834889686761540) (lf 57727649128487) (lf 57727649128487)) (node (lf 16644833494) (lf 1062940778772611108) (lf 16644833494) (lf 16644833494)) (lf 3162383) (lf 136353267253326))) (node (node (node (lf 13355786375) (lf 891789698409218060) (lf 13355786375) (lf 13355786375)) (node (lf 11437512781245968597014) (lf 6272559592575707807752) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 15906676933) (lf 8707854088174666743850) (lf 15906676933) (lf 15906676933)) (lf 3457359)) (node (node (lf 10035389090457605750796) (lf 105015708942372) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12175328519692063694858) (lf 1098953083654569992) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 62129722499121) (lf 8117513256112264724548) (lf 62129722499121) (lf 62129722499121)) (lf 3416479)) (node (node (lf 1319067) (lf 111063492804656) (lf 1319067) (lf 1319067)) (node (lf 51132995625029) (lf 7231889370199221420052) (lf 51132995625029) (lf 51132995625029)) (lf 17249018041) (lf 116559507521576)) (node (node (lf 11342758024) (lf 1098986074036666436) (lf 11342758024) (lf 11342758024)) (node (lf 8191345281055680184474) (lf 1062947375842476068) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3440927) (lf 136353669906516))) (node (node (node (lf 1138699) (lf 81370236092436) (lf 1138699) (lf 1138699)) (node (lf 466985) (lf 936823494652755976) (lf 466985) (lf 466985)) (node (lf 66528037642281) (lf 1062950674377408560) (lf 66528037642281) (lf 66528037642281)) (lf 3490135)) (node (node (lf 3422724115) (lf 12818645028) (lf 3422724115) (lf 3422724115)) (node (lf 114912858300559) (lf 945832893064970252) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986896947) (lf 8117513259410799607882) (lf 7986896947) (lf 7986896947)) (lf 8855193839290336739344)) (node (node (lf 160531382312964) (lf 860288695843356722) (lf 160531382312964) (lf 160531382312964)) (node (lf 121510330785941) (lf 7748515297854340235284) (lf 121510330785941) (lf 121510330785941)) (lf 2105567) (lf 131953073193006)) (node (node (lf 1433647) (lf 1098987168514957382) (lf 1433647) (lf 1433647)) (node (lf 15034196186) (lf 114356189265956) (lf 15034196186) (lf 15034196186)) (lf 3326251) (lf 107764958093380))))) (node (node (node (node (node (lf 90119) (lf 1004384089891045384) (lf 90119) (lf 90119)) (node (lf 11142328842871013457934) (lf 1004423676739420234) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 778331) (lf 1098993765584617508) (lf 778331) (lf 778331)) (lf 3211569)) (node (node (lf 5033287691) (lf 860280997248581652) (lf 5033287691) (lf 5033287691)) (node (lf 16711622839) (lf 747672308155727880) (lf 16711622839) (lf 16711622839)) (node (lf 13282196226605860044840) (lf 945863679390810160) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3539291)) (node (node (lf 12013707411) (lf 134153237332004) (lf 12013707411) (lf 12013707411)) (node (lf 8781650092566125297862) (lf 765688905688498188) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 1098989367538286666) (lf 16443662515) (lf 16443662515)) (lf 7822203192758487072784)) (node (node (lf 1368103) (lf 936846585403932722) (lf 1368103) (lf 1368103)) (node (lf 14832803989) (lf 8117459186528457113620) (lf 14832803989) (lf 14832803989)) (lf 2023663) (lf 136351119769646))) (node (node (node (lf 1409392645) (lf 909832137216704520) (lf 1409392645) (lf 1409392645)) (node (lf 7583703081) (lf 1062964973599031378) (lf 7583703081) (lf 7583703081)) (node (lf 9445746397716005126304) (lf 9002812839971183280166) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3522875)) (node (node (lf 9731940485) (lf 909808494965243924) (lf 9731940485) (lf 9731940485)) (node (lf 1459221260487139332) (lf 990866690986606600) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15772246187) (lf 1098992666072973360) (lf 15772246187) (lf 15772246187)) (lf 3211625)) (node (node (lf 188423) (lf 990883183862710310) (lf 188423) (lf 188423)) (node (lf 131956429430990) (lf 7748569336651822268428) (lf 131956429430990) (lf 131956429430990)) (node (lf 2023543) (lf 1099008059235991656) (lf 2023543) (lf 2023543)) (lf 136349106503696)) (node (node (lf 1035927981531660455) (lf 936849883938816056) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14430036119) (lf 9002956945263654748180) (lf 14430036119) (lf 14430036119)) (lf 3293443) (lf 136351656640566))) (node (node (node (lf 2617319431) (lf 76972189581324) (lf 2617319431) (lf 2617319431)) (node (lf 2007219) (lf 1099008064269221996) (lf 2007219) (lf 2007219)) (node (lf 7315726437) (lf 990885382684278826) (lf 7315726437) (lf 7315726437)) (lf 3211591)) (node (node (lf 13892706443) (lf 1062972117538930708) (lf 13892706443) (lf 13892706443)) (node (lf 118211393151111) (lf 8117504215927661133832) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194287) (lf 9002956961756329164850) (lf 16175194287) (lf 16175194287)) (lf 3342709)) (node (node (lf 1261038683465875464) (lf 1004423674591936554) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 118211795902611) (lf 936830091722522644) (lf 118211795902611) (lf 118211795902611)) (lf 16577650871) (lf 100066832859176)) (node (node (lf 57727649128485) (lf 945863686705791044) (lf 57727649128485) (lf 57727649128485)) (node (lf 1558297154291458122) (lf 97859890708516) (lf 1558297154291458122) (lf 1558297154291458122)) (lf 3408153) (lf 136353669906516))) (node (node (node (lf 13356032135) (lf 945832893937762316) (lf 13356032135) (lf 13356032135)) (node (lf 100617327796375) (lf 7453151213295266594824) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986815079) (lf 945853783786012720) (lf 7986815079) (lf 7986815079)) (lf 3342673)) (node (node (lf 88520417976457) (lf 108858027065380) (lf 88520417976457) (lf 88520417976457)) (node (lf 128657491845258) (lf 7305577262904345001996) (lf 128657491845258) (lf 128657491845258)) (node (lf 132507192107217) (lf 1098986069003403332) (lf 132507192107217) (lf 132507192107217)) (lf 3383707)) (node (node (lf 1269911) (lf 115455096930352) (lf 1269911) (lf 1269911)) (node (lf 64327135158293) (lf 882786895388868628) (lf 64327135158293) (lf 64327135158293)) (lf 7852630109) (lf 7822347321140702724136)) (node (node (lf 3154468875) (lf 1004417079401119814) (lf 3154468875) (lf 3154468875)) (node (lf 6510321755) (lf 945863679390810148) (lf 6510321755) (lf 6510321755)) (lf 3195173) (lf 136355548954736)))) (node (node (node (node (lf 1106053) (lf 1004393985495842824) (lf 1106053) (lf 1106053)) (node (lf 131403384971431) (lf 1062960569982378058) (lf 131403384971431) (lf 131403384971431)) (node (lf 1827035) (lf 129749620686884) (lf 1827035) (lf 1827035)) (lf 3195187)) (node (node (lf 11476770955) (lf 122605479002132) (lf 11476770955) (lf 11476770955)) (node (lf 21072592938) (lf 8707610875103090622472) (lf 21072592938) (lf 21072592938)) (node (lf 7315742795) (lf 1098986069003108400) (lf 7315742795) (lf 7315742795)) (lf 3440993)) (node (node (lf 12013756563) (lf 1004400584578973734) (lf 12013756563) (lf 12013756563)) (node (lf 8781650092016033906830) (lf 909804095509233676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 990906274210873424) (lf 16846315699) (lf 16846315699)) (lf 9150368766067990708240)) (node (node (lf 10847144912193109426215) (lf 105015306682418) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 134705007206597) (lf 7748542319452104507412) (lf 134705007206597) (lf 134705007206597)) (lf 1958079) (lf 8265096203806836424750))) (node (node (node (lf 4630683653) (lf 990866691188293640) (lf 4630683653) (lf 4630683653)) (node (lf 7717969971) (lf 120959097700444) (lf 7717969971) (lf 7717969971)) (node (lf 876647) (lf 8117513239619590307878) (lf 876647) (lf 876647)) (lf 3440961)) (node (node (lf 3154255887) (lf 1004417076045676564) (lf 3154255887) (lf 3154255887)) (node (lf 15302434948) (lf 9002812823478508863496) (lf 15302434948) (lf 15302434948)) (node (lf 16175177963) (lf 1098993765584617520) (lf 16175177963) (lf 16175177963)) (lf 3178861)) (node (node (lf 5838659603) (lf 1062954526560845862) (lf 5838659603) (lf 5838659603)) (node (lf 1080987069898670224) (lf 8707809035685718540300) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 7986896951) (lf 131951059927056)) (node (node (lf 1384489) (lf 101162049855544) (lf 1384489) (lf 1384489)) (node (lf 16711868629) (lf 1062930883168501780) (lf 16711868629) (lf 16711868629)) (lf 3211529) (lf 1736788))) (node (node (node (lf 2617434119) (lf 105012756086796) (lf 2617434119) (lf 2617434119)) (node (lf 16443187349) (lf 630578717843881992) (lf 16443187349) (lf 16443187349)) (node (lf 7852630117) (lf 9002812842170206535722) (lf 7852630117) (lf 7852630117)) (lf 3162443)) (node (node (lf 7600842263877932630150) (lf 105014500835364) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 126458200121478) (lf 945830695518486536) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040911023) (lf 9003074055346641010738) (lf 16040911023) (lf 16040911023)) (lf 3449251)) (node (node (lf 14698111115) (lf 105015306240048) (lf 14698111115) (lf 14698111115)) (node (lf 133605361344659) (lf 1062930883167944724) (lf 133605361344659) (lf 133605361344659)) (lf 66528306077753) (lf 9150404808059149271080)) (node (node (lf 31339370061833) (lf 990899676537126980) (lf 31339370061833) (lf 31339370061833)) (node (lf 138003542139083) (lf 111055640854564) (lf 138003542139083) (lf 138003542139083)) (lf 3375389) (lf 136354072559706))) (node (node (node (lf 9740061023700435124228) (lf 105012756545548) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 9076653869361651925142) (lf 8707529810309797806088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16040911047) (lf 882806686598234160) (lf 16040911047) (lf 16040911047)) (lf 3277139)) (node (node (lf 720655664502898824) (lf 114355585286180) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 44535523139599) (lf 666609717644263436) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507124990160) (lf 8707854103567829532742) (lf 132507124990160) (lf 132507124990160)) (lf 3506559)) (node (node (lf 1237135) (lf 122610311200816) (lf 1237135) (lf 1237135)) (node (lf 64327135043605) (lf 945837291111579668) (lf 64327135043605) (lf 64327135043605)) (lf 25502253148) (lf 8855446054063609479208)) (node (node (lf 15771984011) (lf 990900776048754758) (lf 15771984011) (lf 15771984011)) (node (lf 6510321749) (lf 1098986069003108388) (lf 6510321749) (lf 6510321749)) (lf 3326245) (lf 8855446078252865290324)))) (node (node (node (node (lf 1204359) (lf 860285394489851912) (lf 1204359) (lf 1204359)) (node (lf 1071961176664260750) (lf 1004423677142073424) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1585320401457348688) (lf 801731996492890150) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359031)) (node (node (lf 11476885643) (lf 860288693830090772) (lf 11476885643) (lf 11476885643)) (node (lf 1564847) (lf 8707628889501600137224) (lf 1564847) (lf 1564847)) (node (lf 16040960235) (lf 1062958370958917680) (lf 16040960235) (lf 16040960235)) (lf 3539297)) (node (node (lf 1220629) (lf 882796792805621798) (lf 1220629) (lf 1220629)) (node (lf 62127843434513) (lf 76972793659404) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121131093) (lf 9003074071839315427408) (lf 8121131093) (lf 8121131093)) (lf 7896026197850478526480)) (node (node (lf 96218610196615) (lf 1098983324385181746) (lf 96218610196615) (lf 96218610196615)) (node (lf 1761367) (lf 7748569341049868779540) (lf 1761367) (lf 1761367)) (lf 17248952545) (lf 9150666020136072118318))) (node (node (node (lf 13221568645) (lf 1062954524547579912) (lf 13221568645) (lf 13221568645)) (node (lf 16308953267) (lf 1062972122370768988) (lf 16308953267) (lf 16308953267)) (node (lf 1892581) (lf 1062940778773151782) (lf 1892581) (lf 1892581)) (lf 3547567)) (node (node (lf 5301723143) (lf 990896931314827284) (lf 5301723143) (lf 5301723143)) (node (lf 47834057990151) (lf 7674728314962298044424) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584211023) (lf 129749620686896) (lf 7584211023) (lf 7584211023)) (lf 3285391)) (node (node (lf 14429642899) (lf 1099000915765919782) (lf 14429642899) (lf 14429642899)) (node (lf 50033483997203) (lf 9003001976861882023948) (lf 50033483997203) (lf 50033483997203)) (lf 16712130803) (lf 8265096187314162008080)) (node (node (lf 57727112241189) (lf 891820491177246788) (lf 57727112241189) (lf 57727112241189)) (node (lf 15034138836) (lf 828753594659684388) (lf 15034138836) (lf 15034138836)) (lf 3244301) (lf 1966192))) (node (node (node (lf 9597689991) (lf 882810539720867852) (lf 9597689991) (lf 9597689991)) (node (lf 31339772796967) (lf 8707493781512778776584) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852564517) (lf 9002920928561263624234) (lf 7852564517) (lf 7852564517)) (lf 3293515)) (node (node (lf 44531361882121) (lf 6375735332) (lf 44531361882121) (lf 44531361882121)) (node (lf 1486237360290619402) (lf 8707854069482969071624) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 62129856946281) (lf 8117504248913009967172) (lf 62129856946281) (lf 62129856946281)) (lf 3219847)) (node (node (lf 19059671060) (lf 122608700391472) (lf 19059671060) (lf 19059671060)) (node (lf 1089990970819895442) (lf 8707610881700160389140) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 16712130745) (lf 123156577386536)) (node (node (lf 101716168335497) (lf 122608700686404) (lf 101716168335497) (lf 101716168335497)) (node (lf 138003407855771) (lf 6979715108) (lf 138003407855771) (lf 138003407855771)) (lf 3522845) (lf 123159127523406))) (node (node (node (lf 92368171745412) (lf 1062926485121916940) (lf 92368171745412) (lf 92368171745412)) (node (lf 3825655849) (lf 828737101985251336) (lf 3825655849) (lf 3825655849)) (node (lf 15503777959) (lf 945857082320945200) (lf 15503777959) (lf 15503777959)) (lf 3408215)) (node (node (lf 936836693155233928) (lf 120959097602084) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 100949364644900102929432590) (lf 828739301008506892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 7748569370736682729546) (lf 1990771) (lf 1990771)) (lf 92368640737296)) (node (node (lf 8191210140627507527822) (lf 129749620613168) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14295916693) (lf 1098959680723877908) (lf 14295916693) (lf 14295916693)) (lf 2105595) (lf 8855256906177794457646)) (node (node (lf 15906201741) (lf 1062958376529264710) (lf 15906201741) (lf 15906201741)) (node (lf 123160135155924) (lf 1062960569982205988) (lf 123160135155924) (lf 123160135155924)) (lf 3162411) (lf 105012756471820)))) (node (node (node (node (lf 872488965) (lf 882780300131205128) (lf 872488965) (lf 872488965)) (node (lf 3288719377) (lf 1004423677276291154) (lf 3288719377) (lf 3288719377)) (node (lf 17248821469) (lf 936839987327270950) (lf 17248821469) (lf 17248821469)) (lf 3359035)) (node (node (lf 1155085) (lf 891817739512496148) (lf 1155085) (lf 1155085)) (node (lf 1613893) (lf 891787497708060680) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 1098989367538040880) (lf 16040943819) (lf 16040943819)) (lf 3260771)) (node (node (lf 14295408787) (lf 1004413778718703654) (lf 14295408787) (lf 14295408787)) (node (lf 132506252353743) (lf 7674728317161321299980) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712114405) (lf 1098993765584797778) (lf 16712114405) (lf 16712114405)) (lf 1179664)) (node (node (lf 100617059360903) (lf 882806688410271800) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430134471) (lf 9002947938064399990804) (lf 14430134471) (lf 14430134471)) (lf 3195139) (lf 136351656640566))) (node (node (node (lf 882786900221427845) (lf 860268902083624972) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1515699) (lf 129757338239080) (lf 1515699) (lf 1515699)) (node (lf 1990887) (lf 828755793683021866) (lf 1990887) (lf 1990887)) (lf 3260741)) (node (node (lf 9731956871) (lf 81370840555540) (lf 9731956871) (lf 9731956871)) (node (lf 1468229558850871302) (lf 8707754990291166740488) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 110620845065368920025317422) (lf 9002893911361545863218) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539313)) (node (node (lf 963870385950048390) (lf 860288695306485802) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12470512453668838203410) (lf 81367081975828) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 16577880279) (lf 6715398561528040243240)) (node (node (lf 57728185999399) (lf 909834883244310596) (lf 57728185999399) (lf 57728185999399)) (node (lf 16644833492) (lf 93461709930532) (lf 16644833492) (lf 16644833492)) (lf 3375377) (lf 117661971955796))) (node (node (node (lf 11208351879) (lf 1004411577950584844) (lf 11208351879) (lf 11208351879)) (node (lf 101717107957927) (lf 666607514862911496) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443547845) (lf 1098971775352242218) (lf 16443547845) (lf 16443547845)) (lf 3490127)) (node (node (lf 10035389090457605750792) (lf 107764957872164) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 120410416439435) (lf 9003074032256896827400) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129454063665) (lf 9002956971651933814852) (lf 62129454063665) (lf 62129454063665)) (lf 3441021)) (node (node (lf 1319063) (lf 111057050353712) (lf 1319063) (lf 1319063)) (node (lf 64327672045651) (lf 8117333085738890510356) (lf 64327672045651) (lf 64327672045651)) (lf 1153058410315284664) (lf 117659019165736)) (node (node (lf 101166412513416) (lf 1098986069003329604) (lf 101166412513416) (lf 101166412513416)) (node (lf 9224371956933029675162) (lf 1098976173398310948) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3473695) (lf 123159932829786))) (node (node (node (lf 1006739467) (lf 122605478903828) (lf 1006739467) (lf 1006739467)) (node (lf 8120639529) (lf 945830694041714696) (lf 8120639529) (lf 8120639529)) (node (lf 13282196226605860044900) (lf 1098979471933243440) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3539287)) (node (node (lf 5570207763) (lf 6980100132) (lf 5570207763) (lf 5570207763)) (node (lf 131405666967751) (lf 990868890009763852) (lf 131405666967751) (lf 131405666967751)) (node (lf 7718199347) (lf 9002956974950468698186) (lf 7718199347) (lf 7718199347)) (lf 9150341744470226436112)) (node (node (lf 160535408869413) (lf 882810542271004722) (lf 160535408869413) (lf 160535408869413)) (node (lf 134704470319301) (lf 8117450179329202356244) (lf 134704470319301) (lf 134704470319301)) (lf 2105535) (lf 136351119769646)) (node (node (lf 26941189349415) (lf 1099000917913403462) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832845012) (lf 1062963868517138468) (lf 14832845012) (lf 14832845012)) (lf 3359023) (lf 12818645087))))))
set_option maxRecDepth 524288 in
private def p25414 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8226dfca9d155a0dbc52f4db98b4a18fa6dac6b70d19365e0e08bd69afb18cc34984189adf19042ee4d3980ae01640bb46f18b4e1772377c15b0d3d1bb6262830c8dd7115436246e9979611545ed46e787e21062372c36316cd1b7606282128db7131c10a46d78ada113c2b746d5817a34e2108c29704211b3e14a8d968d970a5c6dc46c9804635f203dc27b00f51b0e2078dbe8d7b00946da469585023722306c4950c191a260b186ca8d0b00b46ab4637889a35ba1e3c407078d0bd620582f48b7b18dc2de46358c6e18d2313c6370c4d187631b861c8b9b18dc2e6415b8d2a056a2eac6950ba9197e34a865e8c531a5434245c38d2a170a2e5c6950b950036314800c8bdf18a42f745bb8c5216ea2d9c6290b65185631486148b4f1a242d346658d1219922dcc6890b7119c6344867080ab1af402a46bb8d7a1aea32ec6bd0cb9180e35e86028cf31b3c33c46b78dba1b6a340c6dd0d01188636e86208d371b9c34d45ab8dce16aa33ac6e70ce9196e373865a8c3f1b9c30f46178dce185a35ac6b70d85198e36486628ca71b2432946098d9218222dbc6c90b6d12fe36b84be8c0f1b5c30345e18daa178205dc6d50175166e36a859a8cd31b5433445758dda15d2351c6f10ae91a8637485748d3f1bbc2ba469d8dd615d234dc6e50ae912fe35a84be886b1a7c21a46998d3a10d22f1c69b0869178634c84348bbf1a8c21a45dd8d4210d20adc5e102b517662ef815a8b7b178c0ad45ad8bba056a2d5c5d902b502ee2de80ba80ab16b402a400d8b5600322d3c5a70019168e2d1800c8b3f167c006459b8b3600321e2c40707890e662048398873710241cd439d88120e7217bc40b05ed105e20284169b3311dc6cc4d9d8a2236726fac4531ad537ce02e8d6c89eb0a5c27a4df180760aba32bc03d0cad085614b821484370a5c10d430f88260c3a1edc40f07b50c262098308860f104c183430d88260c32136c29504d909c614a827084e70a5413943ab88220eaa135c29504d509be14a826e87c7103c1f143df881e0f7a1eec40f07b90f8620783e0884f10342134d63852a358a1c9c03d072537be26384f29bdb03dc02f81a88d1f1a3c2e4c6cf0b91085e0d281ab08e2085a6f5cbdb0ace2f526f4c3cd02ed176e2ed815a9bcf00bc1524de58c3619f634a867c8c331b3c30c4de380be05da6f0c4c709d9377e0368a9a8d8b146415286410d89377623a855e8567117415942118b2208440bb42d180ce11dc1684ddb8192031400d4419880a10626ecc27d0e8f09e43a34dd7852e030427a4cdd86ce33726dfc14f17d302f40bb45d78c6e175a5f3cdbf17ce2d041b08be88837101420d4dd5806e0ac26e9c4c30982110a366c6cf0d99374620283ef0831338e5d68ce306ca34726e6c5111b99373e6478b7706ca32ba6e6c11306a9372e20284191b0e0a6a2fec491010210d40f486a30c5217f26e4c27d04f21d3a6e3c411081a0ee26e2c40f08220d426e1c47508e216426e0c10906a936fe6df8b4906ba2d2a6dfc36b06ca300235cc6ab0b631a242d845ff8d7217fa6dec0af0411086614b82189b77112c2424db9842a36de26784cb088536d622582a49b6700ac6d8c451054d190634486409b5f10f421f85649b5b10e421d85649a6b11dc69a4dab8972088c05782069b53030407a4da788a20a8a6d2c44f004606126d1c453092202046b581e91b4317dc2f24d8f82f2363a306c08903d103e636a860c81e703e40b080f29b3f030c0784d9d82260d622d7c5af0c75366e01282a29b33097c69a4d97803634ec11d826e9b2b02441714d938c56364637385fe8ba31b742e84d8f818203da6c6c09105c9362e25182e10ac2110a185c413019a0c2a6c4c09105cd361e31986938d2a1a4a6c2c0391a8a006a6c1c03d055d060e22681829b0311b402982c09aff025c21e81f09afb06d46bdc1811af301bc2f385af8dae16ba278c4c709e135de35885e8863b035c26c831c9aeb07340c04d73803e035c0514d718b3a18e26b7c1c7030135b621b82cc9ad700a40c24d69891e12b26b3c4910959359631e86b18d921ac26b1c547027a09ba327c64f0daa18e26b0c4d50655357e32786d50bc9357600882ae9ab703a403a4d5988aa00bc1b782a69aaf115c0c24d5589f2354e07f833e9aa3193c36a85b49a9f04ac29581490aa635362e586950da1352e26284f08d9705840af82190b0e09c227ac4c7043101ee094852d04ba154c30b86e70d9501e603d800f00f113be277857b09e93526253809b05c9351e21784829a8b04140818176861713441854d43852e085a6a0c41309a20c3a001c0030c1d34fe209830a8c971a2432546b98dce1ae2322c6d50c9d16762ce86448cdf11ac0c845f78daa17da328c6470ca116962d2866e9a7b0004353c469057d16862d086a68c8f1684323465787160ab2307c48f05b117ce2f986d70c1d17ee2d485fa8727117c1c982b084270a5c10945a98b52195a2fcc5f30dae17e22f8c6d50be1170635e85c0827704dc09d801a9a7704e409a801a9a73103c06180bf00360d241ef83dd09460b9269bc0af043e037a69ac067035534ce30f86e70db134c60388073003534be3db87b506321c7a696c05f00c605da387c22104521c3a695c03b056534a66948d2b003e008c5704d2b9a52296c0148a4a9a530084013802d1499) (q (ReplayFast.packedGroup 6 0x205c248846909f617842f2817e9dff390c2414efd8922178277dc00f055d3bb622681cb1dd93be600982b09def1c14110872e9dc710f4172417182e210241c78ee10b1e05cc14a8297055e0aac00780111dc606b421e82e7061e1de43cc87ad0a6a04cc25e8eeb0d3d05c6155838f1dc205c42c5837307561ec277ac43f04793bce07f84f906793bc62458d8c9ddf1134776ce4503053bae20580b902b5167e323859e9ac30bac0688d6091ef0e0c47b4ee98ce217b2773c4ff0bc13b962d385ec9dc716140b5837307060f7a770c295052e3b7e23b806703593b7624d8d889db701d476cc01501513ade0188459110124ce2f781849257116448649218bca17b42f486450b721ac416c80a3062e12b21c7c38f1255246e2a483be922b0e7c16748cf85f23522440ce4b03090aee23482ba871f0e3c44088cf089a195c48a890d80620614485c5ed101b1904151438f871e0d6c486893306de0d9c48a8921121617942ce892b1d6e10ec1568dd10026203448d83549dab0f246c44eb7871e243475b89329da3035c0374ecd873e3b2e02e82ce925f022424a82da9223117c155490d849a2444140827d1da2233c48585e50bce03e42d0892b121a11342188484909310741db438f9da20a5448585e50bd603e435a838f125e24cc765824d1daa244413c82810f52147c4244ecb9da2242c2f280f90bd61ad41c7892f1266243612682471222243413c8232925f3b3428c828105322444317823f0c322434492ce850465212676c880d071e233c0168849124a242c2f68641070a3754765438f919e2124492844508b2115c48a838f1265242e467802d030a111422c89151d66242a424c92f1266159c424492f925e203476cc1431db1242e40688cf12163a9a76cc24d122124be467802d1d72245422c892f0bda0612497c8cf08b200b432082a6909321244974ed780ba356a1c7c38f055521260a988489dab091c48684ff06ea2482769c5050a4921260fc88489d9b13ec766890c9da303fc07e89210226243203dc4fb005a06142f280f901fa08cc2f586b506ce01ec28c4113852a044c288823c9d9f126c2594ecd852a13dc27c823d02262482765c2a712293b260be8ec78b6e028a762c44709b612b2761c41d080116de2db85e89d8311746ea491b872e0e7c48d8ebf88d201241604ebd88d236ea6e0c39f1b813aee27f810106793ae622f83891ba93ade1ad836f0556245275ac1850a321ad42f54eb3806e0aba758c4fb0a31242e0e2890a9bcb37941ce4eaf852a0a5c756c05b0349138e25c84e29d570c8c3764ea98c2e18aa1a6c43f059a0d341d5450f8b2613b2285c50f0a15397e00d8ddb1cbd3a9e016817c9d4b117c6f84ea38b2e05e419284269d43350c10c81ed0332110a74fc5790b0e13b274ec52b02560e7274dc0bd017e006a2e1c5c305393a662a282729d2f14d4099825c9d2b0fc40ac4e93825614ac1cd4e918bde177a747ccb715b607146074e8d83922f5a745ce8b03a2070c6074e8b97b2072c65b46978d2e3a2c5f281c518f53a2e0e981cd17911a5e54d8ab5038e29da30ec41b1d0a187434b4e899a76006c11a826e9d0f0dd41d54d85811e361273fc27b1cfd3a1613d81290a5a0972741c13d07553a0629585509cff04a47174e7d822204340bb4e7b86860ef273cc03700ed39de094812b0f4539d6008801500ed39ce1f4856c8f7b1c9c3e983170f7939c62bb84f29cdf1344066830c84b704cc12d4e6d8c4218b272bce57054536ae6d58d910c560a722ecc0c9033e086206ec5d901b939ae02381929cd3160c1ef4e6389a2398a271c22309c5399e1f887e49ccb00d403a426b826a09aa348c65d0d21381625a8e049cc7033410c425b8a6a096a730c14d02ed1bc6023846b0de1175e2eb856c9cbf07ac6a14e5d8c3e16ac1488125045a09ba72dc195042a084c2c3816f04e137260668dc89cb316ec3214e57890a39562d0863a89e307dc2784e5380760aca6dacdb5083139460b480f69ba300dc15645c78b9218bc14e4155823a052c2e381548d1f04743478dd08cb7196c17a4e4f85360564726c5d50c65392e71382a48bb317042ec468f8d1e052a724c5bb0d65391e29f85908a17142c2c84207897a081a722c4851c8716842f34e418b52177271fc05d00e938f62f281848cb7196c06e45d18ba2106a71dc597084d38e614d8e378ade38d635b862c9c670654138816f09e938c634e8679073938160558e049c5f106c34781489c5b00ec1564e2b80d6061c0ee4e298302389e2f786428b7f36442df4e2580e6029c0794e238532172e2e581489c4334ec1384e1f8962110a70ec0a7014a006a70dc3e307c20d0c20045d187e21014345868d0c3e174435b82930522055c0ac856f0ada1b5c040849109f603f425686af0bee03e42f081e9046614cc25d869a8d7f0c6411486be9c2f087c0578e169c3300e40544e178536170c06e4e1589720884709c29b0dc718d427145d78bae1b8a708c1f103f5383e02d81a89c1b11741554e0b88ee0b3a704c3eb078d381e08e81569c0b0a4c0f28d429c070a6c700c6330d26106a2e1c5c30c6537fe0608d429bfb054c5b94dfb818237da35fc29b0d77361c20b44e58d76139231ac6350d7d37e62cd86388b8f17442e345cb8b9618ca32dc65b0b7d37de2638d429b9313446a14209897a) (ReplayFast.packedGroup 6 0x1ec78b880c91cb03a4732483782563a042ffcd4d0289138e11184e30bfe36f2406c17111be23f440688ed11e227a42ce8639130621ec4fd883710f63b8447281af1d7a153c51d4f01835a289e21e84b293d305c446f880d11fa23b44788ee111ca11a414a829713d2241c22d8525087e11040d384b3035e135424149e993d221ec0b888df101a23f447688f11dc22394234836f144e3c0446e49e982e2237c40688fd11da23c477088e51e0e23744f489070a9e3af40d781d51d5e2022783cee111ca23f42348f018462202402482c11deb0e5c1dd4a3b84962372513c2950a9e3af413b87a893f7094448349f789363632478c6ab0c82260c43d88f1120e27a622d89e891e30a841b188f102120a8c00e812293d30a5414b824f0a4a10fc0d381ad00b6078a4c1c02f054a0d941b788f1120e1414486c45b0a4923b677088e5052a0a5c1ad8837035e23b4404805b035a10dc21e890d0d561904150490d88d2120c26a84b291db11a4024835b0d7a18e42ce82bf05d618ec2d086430b660094037848301a20c5c26a832b11d920de14a8695051a2372406cee111ca23f414a82970a922034118828b101206940d387fd004a005400b843d087e236441b835b0a420a94483890b8c7e13ec35a8518906f0a5c0f888d3009211a46cd86390b3a0afc16082eb072e0b941aa88eb11e21254773480d8a923b8447288fd0b1e15fc14a858b052e23742af845b101a2024757805b035e06b475e843d0d5612cc32084f305460074015807501d22112406c02503aa3af440686aa8a0f00c44f481808463075c75741718a0e3b840b889b713a6237c4ec8469046220740e680231e4e0602118cee1136e11a475781d7035e254c4ce84db0a9e05fc721848082e3141c7708171046224344724231921608c44818031130620dc75781d7035e26c40c0854f13d3179c2d08ebc930700c47804231921611a427d8295052e24344c18809009200944f481af034a069c00a843d03e2234c24882310bba23ac3258f1b05c927a601287f908d227ec4758f0d11a612442f086391b4d260e28a858f0afe162c75781d709da235446e855f09b6153c3e941718a0e05c447e8a3b131e00c408987fd144e28820b8cee102e223944c189f70062044c3fe89e9144f06bc1b181810bda19046d841719e42044c3fe81af02e2240c513803106c635be725818082e31ff40d7811308d20a5414b8f1711e213e41b18171035a10f421f823d0032041c0f8887b11a600bc2488d6f054905c614a82970082005400b805b047a202422086bd03e218e40b888d28ffb0a5414b81a5034e005c77a4507852a0a5c3fe8f1d1e423c8c00b805b047a10fc28381a713ba20ec48381af1e0d3c8e7908295052e06940d681af08c63c8c46f89d902fe3c9e2f385a109063c9626d89529e470a5414b81ad087e08f408381a5035e044c7918903144e230c018818306ca392a791c295052e06b421f823d020e118c0d281af02263c44478887b06ca00bc152863b0b42120c26d88d49e2300c47884f219dc20a5414b897f130623644ca80311e4206940d78183035e11a42f385a10906136c4a74f218062016c40b8f01839a3c0278ec9d311fa29044c780310226092451088bd06ca22023fec7fd13a6242e47e890b1e3a20ca78fc08f03e13c7647e803112e207147804f1b85d60afa485c0311d5e06bc4854f198102028a6b3c41d06611ff614a82970ffa359c78a890d13ba20744ec8eaf03ae016c0d78953133a06b426d8437087e05fc2f285e701f2168424085490a4a0dd44e384ff020209ec1194f178062242e4858180904f3b8414a8297034a069c7578041002a10f4410882705ca0bac3534f159dc20a5414b846308d206b402d88209acf1ff4770880911ca240c7578469035e235426d84830d521ac46b38d6911d5359e7868d6711a51ff67708295052e1ff40d781cd034a069c46f88e51206010400a843d08c600940f888d3046223ac17282eb0d4e167431c8d9a8463124404482a30c721784118859a8ffb3b843fe89b71e0e2392788cf0505453c0678881808ffb1ff446f87f9120627ec78088ea9e2713643db49fb804a11a4024848f054618e44fd863a9e0300943fc846900923c3446984911e021aac2ee8483090a13fc27e84d70d3e19f415186390b3a3a4c1604f118bda3c063208d9a8ffb11a40248ee10b1e05cc0118f070ffa27640c18f010bca17b42f389410b3a16c42d08f0d0d4e01bc241830f01a2135418b832b13853c3e2f781808cb711a402485e50bda179c2ce85b10b421a9c03784830162136c26b865a9e1b0a5c785c4a7013607c2784c4db09053c1e0188d9b1e0b190c781c5ef03053c062348049092206042f285e713f716742f085a10d4e0b0427f84fd0906121425b89ed9d2619f434f49459dd20cf247bc023030505c62348f0480f70e3c7708171088a117c22e8297052a10dc0d381af035a016c21c801503e210ec00b823d1e02010400782ad00f623dc4fd89f70706159c4f6407b91fa29044c783730716288403d88bc91ef0a5c0f888f7129a252c1c18567128923de78189071206159c47b4f0388d2008c7818997148e0dcc2488a2b030213fc7484f0388d23c0c0c185e51e0b16742f086a7092a124417582e514193c0e27d84f906e62622780c83b106e208441988091022))) (q (ReplayFast.packedGroup 6 0xdbc3a68887148201ec0c38295052e09344b881ff135a076c12b873e910f01ec0d881b312f209344a8418d80f622dc0c688c9110e06c4445488786c622c422c803100f606044a685e5085e118c2368645113e0e7c16482cf05d6005c1a983c10792229404482dc831b1164018807b049a07e40c288971186222c2f28257036612440ff85f70be206340f4461580f606dc235894b0c2a22dc4438897129a0934464494d88b200c427d8363030222c42f285e10916125476a88a4910f01ec23581b708b200c412b81810bca17c407c8193001208cc27d88868c2b01ec23581b708b200c41b488c9049a225c12b81810bca17c430a818e92970dac1b7888780f606dc22c8031030217942f885ef00f611ac0fc8887129609345238979092207fc2ef822f031d252e2c7857f09da01ec0c38297136225444a4c1db03fe136c3a2488780f6095c0c781ff1c9d1d360f9807b030e163c2bf8295110e0dbc4a6824d03f224fc4a4894b127213b40ed82570366136c3a64e4d8466095c0ac8e4d05313cae22c80311c961a12791c1011e453ca622c803103093c8e27f833e920f01f40f848d989b6274a469c223032121ee22c87f980620a8a30ac1ff1115173e11888df1e46237446c8f290496093443d890709f6115401788450ff207e40f9890311a6159c2e78643054d173e07e807b0c2a003411981290b56173c0ac400d810a012c0064f298496093443d836f120d3c8e42288d900f6095c13a8187052a0a5c47e81f31e453c9608481229e4706fc46988d503b607fc39f4f1587860cfa780c18f086208ca118c231108a3c040f988d29e0308c403d829711aa07fc3bc42458be20642118c231048935be0d8884e944300cc76d46d180260064054418d800e0632122c2451e0222f43688f231e02044c6b78365144135be03d80311e2926a61de87fb87760e1421346d19e46091478087fb117a00c408986d113520d946b746d18062044c12187ff1442290436881808ff701ec0d8888b00f606c43fd8979048625423fdc07b036200c4089818512ca1fec3684f239e02274a78ec1b112a51b4627c836701fe01ec2f285eb0cd21ad419e833f0a3214ac09583eb0aa6353c36880470c52056c2cd8087078d3c560d98d6e9e230d8c4d44f0180f606dc7888f0091cb01744724ed780663b5a780c07b036e05fc42b85e50bd2179c2fb85f10c12168478a881d1e3a2764792807b08d606dc78084809e3b00cc78e89411e46254c03d846b036e07fc0c8822b00823c9e06880749e473c744a0807b08d606dc26a895309be07fc4e181910c1a03a402989bd136e0be41954f158bca17c442b807b08d606dc02381911e2a276478e8f2192823c7e0ff89529e3b0a5c24e8f1e9e2b01ec0db846b0bce16847808f2509013c0678089dd04860a044ce4f018a9e08fc4ce4ee187860b6a722c4690092120c0378317057d356e0bf8a3b9aee12b2517c46909b2120a4fdcd7301ae001c03749f389be120a328c2ed0006194469e48019002009400f885690032074015880093072134786886091db11a4241483b80b63992419c65105b1209e11184ac904314141aa481187120ac2406c0ff0ffb0fac19f479f84f20a043cf45af8a921462283c0810106250478689bc871f00c46b74171804a0a942d7806e80f701ec0b882318462113422588de8463274c22c88fc82e301ec1c78ee102e2203428389d313e600c43fe82311066012440881810bda16c40378971071e08c441980d503f221ba408c833038a25c23fec9ad0ffa06bc0e48eaf10651ff64d6857f0b161ff44198143117a2044128855e902326b414a81e30d291ff601881810bda190414a829700b606b421b843d087e1ff432085b9006207e40fa886f129202044088a411ab2028c45e80d11cc9205e1d583bc902328ec29247fd8b1e15fc2c5855f0a4212cc27982a704a222f41b58ec3145d19ee0198d5a8a0f0e3c03d880d02e215fc2c5867b0a921ff42af845b102e260c40b8295052e00c40c085070bce1684410806b1022118c0f181a690433b8414a82971e2a2084240805b09aa3c0240bc1af0396073475788188ffb0e3c03d87fd0a920a5414b82310516069c2318817102207342ad883a902300c44084817852e0e3c14a828b034e10dc118807b103a07344c147fd8a9215fc14a858b052e14542af82310516069c23187fd103a073472288f68ffb00c43fe88118302179c2d08dba8cf70e3c03d880d11da20444fd465d8cba19ea408c80d1e2e1ff60188295052e06bc0e681a5034e3abc3fe8f15002a10f440b81f109f620440c285e50b3a178424a882693f701ec1c789fb02fe0e3c770807b136e11a42f385a10906179c2d0838f1dc201ec4db8469090a17b42d8838f1dc226dc2a7899d04622074011804900de08a44a94f1b8b42120251dc35b054d23b61c7807b101a05c4476835b14763c1e0188880947701ec1c789dd08b6260c4fdc1af039a3abc40e4983871e3b8403d89b708d212ac14a829702fe17942f685e70bee16742d885a109061354259843d093612740d689bd1282010402d860d057e207425c82ed0046138c03748ed871e01ec406898311da27a635685ef02fd260e14a81af03960734757828d103123b61c7807b1dc223b44db846909060e3c03d817113ba1354478c45b0a4a110425948ed871e) (q (ReplayFast.packedGroup 6 0x2d4531854f14d902d601e803701fe040411f8a6080ab22dc0048037007a00742458055016a03fc52d8a671aae179432284bb03170e0c53540b5801222dc02a84f906b600dc01e801d001e02d452d8a6708ae020c71e843d091619a42f0859b067a0e5c15c8670816b22dc004818b0e9a062c22b803700aa122c27c835b003a19cc2ef833d016a11a415c86850bca166c0418ac2816b003c21e8397059e00dc0a980b4831700dc02a848b09f229ec0c5866d0ca6230c25dc0831dc1062e1ad8037067e0f0c461413182a6230a05ac3831579015601b849b00aa2a1401b891a80ab02d4116801d007a00dc1ad84a70936122c27c845700aa061407f85e50bd620145378a5d0bc21ad46d18519097614a43508621052102d601b803d1242015408080ff14c101561ad8457001e007401b84f90936129c0c2848b0bca1784334843d067e0cf42038397059e24f42b3805507062a4a02ac5310102368c2cd84bb026202d40c582b900aa15d249eca97157e020415c859a924300dc24d8a851237159c461c383150122de01b803d14e200240a9838315b122c6041848f124119c61678a648c2719c4309400980120aaa455c5430885229624d82e4913f10f40d44899894e0b9a44bc447145e390c0c04009807600dc01e845f08ba0aa400487ae91230a2c1df483f81ae03cc38f465b883a0c9a004c00f0022007408e80088b3f123c30783351ac212b219ac083014500260048baf17622d345368aef1bea17b42d885b9066a07145b9433595de0d7c5d489fb1d862e6a18ec3bf10f2164c2c84009801229bc52d8a7114960d7c5358df50bca17b42f386450b72168419a859f09aa1364534841d064e0bac307831d14cd167e222883e866b071c52f431d8b3a135426c8a690bea10741988a6501a211a40518007057d002621c8445086e196c19a859f00122d445ca81cd05ca060417585e50bda1674332886117160be418e8b9e801310e4222843700122d1417382e5078222641af8b4b09f210dc44b88909133074c59f489785d61a94355859d0cd216e44308b43059e0be41cb8b470682002c6b94891888a22445a385f5083a2d0c48d884c9123136441fc517091100260e681810bda16c42dc8009107e27ec5c6483f86be2e4420e8401172100260e681810bda16e42f286690b3a0d7c27c82e705ca0f041758861107e001c0048d7306820e5c1678890907f07340c085e50b3a0bac43083c10bda16c4334835f09f220fc1a08397059e2e1c4248ed1170920fe0e681810bca167417588610bda16e41af800b1ae620fc448cb871d862e1243cc3bf0a760eda41fc1cd030217b42dc8d73081e0b3c17c830511562e641e883a702ee1084200459f97662d3c5c984f9039a0cdc17382e50bca17b41e082eb0b3a19a42d8886117120b3c17c8397173a0d0406b800900dd0cd60418335169e0cdc2f685b916ea03540514337839a23da19ac83f16a20d7c5a583350c8a1abc4438ec3168d0cd624780830c1e0b6c1758335066e0b345a184690092167c160483f891e020c0e681810bca17b42f486450b721ac430782db1ae6028c25682eb07820fa406884d506560ffc5cc465b8872111421b8af115c22bcc0e684f910d20d7c2f285ed0bd2179c576859d0b621ac42d0883f15ce11a472285e1091e196a41fc1cd108620fc16682cf072e0e9c43c8ae905ce0f4417c830502ee2bac21084d91236122243cc2eb0cd2191427c848f110e2bac43c83c105ba002c1a04887891e220626c84ac90f310741fb4869839a060a432c1cd09f204044a288f690c311a402482be8c1f020c307485b8a32152427c80ff1dea0cf2429c46b1cd5213623484848fef19cc3a6c5ef0d0918562a38e828beb10e421b82f9059a08be00a82e48407064411586090be9079e6dc82a6831b06c40c0404f8b9e0634027845900620d6c440418d8b9e08c403d897f10ae22640f3807b1e3a00b407e807b0406063a027c5cf046201ec027897f10ae22640f9802d01fa25040c6822f1e3e063a2f9c45709f6060427bc23301f21792117cf1d00f5063e11785e5030210b421482330be6063a117c5f101f23c020c6c5cf031a215c118897f00f6095c4ce822f09ee09344ee44f780f607cc4a0836706da271c4e681f90d0a27644a985e5092206c42fb85f10c1a07a44de80071daa0f240c8844106a211b41cf89b6845f01ec42b820383e63c820c6c23112fe01ec42b818d03cf095c4ce80fd049a08bc4ee81f90d0a27642f2856701f239320c6c1f3128201ec14a82971e3e1dca027c5cf046201ec0188459031a214c41f80fd009e21340f3885504ae06cc0c085e50be203e4119843109ee13fc0c988650082014c42d8297073e0b3c1aa843d003207c20f3c1e706de093443c41e788b200c403d8e4b1ade0602027c0fd0fee11640188615009e21541268f2b10f1013e03d8295052e095c0d98773030207fc10181e70bda169c027873f853616ac315461581fa1164018836506d60dbc432886910f2141430a824d10a9185603d8257036606042f285f101f2191411984330862063c0c981e70082014c42d839f05960d4417583c107920b74430418d80f6061c2c7857f052e07cc75b818d112224f41b78997049a07e44be8995129e06cc4c784ed1291063675b874d0c2a06341b588bc831b3adc3a68615031a) (ReplayFast.packedGroup 6 0x11a415fc8d105a223a215bc3630d79064e6be829c808b189c022412f8822104c77d82ca825b0e0c1fc4045801a1044201841306fe011445d88a9119a020c22482c1113a00ac1b482a70c7218ec2f886450b420b6415f82db092604bc45182d11362221440380470382166c6dd8193025a152c2a785cd028904be46688bb113a0da4224802b054e18e43228083057e0b6c21982d70822103c17982d30f920da4224802b054e18e415b812f0b350b4e46688bb113a0da42078333072a1f62097c12f06d2112401582a70c7e1ad420182d30a561462169c5ad07350afe16c8369089200ac153863f0d6a18e42ce84110806103c1e188b51b3a225427d8eb10a96178424982d30d3e19f41f383990736014415f43e7881a104420983e70fd50b66208841308d611a444282d111450b0620789fb116a0f0c3d9424186e62772022c045028f0e2c2d7404593ae0dfc006874d0b52112c0158045028e280c508835d09f20a9c31c85e10822104c2358469123e0b444f1414780560034225874d0822100c2098083048228b40a383690d7a1a8c31c863b0b3a17c432285a105b219d416089eb05a2248c235804710a6064424284830a5a12e4178c1290ddd0b06234804905e21714160424180560d7425d864f054d051e006844b0e9a10342088a2d105a0da44d882a713d618ec2d083bd123215244918ebd037a25a2022c9d706fe16a4015800d08961d342178241140628b42498369054e18e431f86b5008a20b44d889eb028e014c48c8922828f1d344d889eb0b3a280c0418a2d086610bc2cd82c10d4e04bc1698146808b1d3402280d512d11716242854b13d901161b486a30056112c153863b0b42100c47a81cd0b8a05c42a580450ddd1a8e225804301a605c433ac1cd11e909061bf82411422275c2d4800d086619d22e6c5cd0d4524662be840d082216241de8a450abd19d6015844b06ba2462120c9d706fe16a4015800d08960d7415386390cd215f420684110b12248448d899b077a09042af45c5889607342424147881a103c03585190a96153c3ef8e2f028e0bb42e286750739246e219837f13ae16a41ae802b001a112c48cca47054d16a620684111382246c2d448e38822104c23584690d83246416889ba8b5327843a689cb06be13e400684490806238c2d4842f0a321b042d08485038e255a2d4c35f078613e422484bb0caa16a42d285dd06720cfc232846708d204bc71845a3924204042d14a45806a28ce0eb89ff80b601da49bc411082624dc16889fe93af275c512c74d143d275e1bf85af001a28e44eb838b13a211241ad8a4a9417103420883bc93af00ac1c589d0856700f4159492992520b444f8437f8b5e00341c688bb06fe22a24c9c1c7111d0dfe1ad89930cd221fc226802912fa17b432082a7113a0dfc12388b5124222524c9c5e510fe25f62268d6a92430f0c791400d801a24062d7840d082214841de48c1881e104c6ca47f380a611b415f400d801a275c3f987ed146616bc1b98a25081e104c6ca8a0b078623020b2c58d0afa1034209832902ca0c9a460c40f0f6521ce17084391d651fce439800d13ae1fcc51985af0716054c46045a38b4a168a3f9c00d13ae1fb6206841107060eda341c35b0b5f103420883b6801b2914006835b0b5d0036006803112010fde2af83bc801b291422a82a70c7e1ad400684f90a3200341fb811706660a7c2a48dc7072a189e206840f07f90fde522800d0fda189c4608a33081a103c1c383f68c4f0f0c2b38921141500363f68a4508aa0a9c31f86b50c7203e432184110806103c5128d9d132600343a688c0801b13ec22a80fd0a3208cc1f583c502521a0c34386190c4e16f4742800d05251fb65228455054e18fc35a863901f210442078a5d144a36744c984fb12fa28cc3a688c101fa146411983f1081a1044201840f08261fcc3f681331d2602cc2d6c6790b5925f61b8897c94bb297452242838506353a52ec45514970a9c27c8a478c7e1ad451fc40d082202da3a6c3770e9916be1b783630b5e2302517c48f07860b524fdc373081e10444eec3531b8a273621d8ef8938f156c6e349b18822104c298499588ba37c24bec40d081e0fe24a6c45d12970e0c155494986e6375249ec44106b124ce20784130136129c17449218ce228fa2d7c74d144902de2d783bc816702cc05b859a916f08a445b456b9c6a15aa48dc5490779234e208840f1b39081e0ce844282eb02e4103416589da05d40b2845d1d66230e6f880ee916f12dc18b84e5853a139431848b185960b2442fc00f086e0aba3a6c411081e1d32425c5051b891d3608483528dc3120c469806e8dbf217c168884a8ce3103c209866d89360b82298c05d0595062e0338e0a8263395424140b583a63c2202ac00900aa00dc01e813114b5015602a88b7001202d40c5853108ae13e41ad8037003a00446fa85e50bda17a40a986450cd216e4358833f07820b9c1c18ac10b3e22c45634531803a02d445b845700120d6c0c584f90d0a17942f685eb0cd21ad419f833d0a32101c09581530a5615bc36f86e10cf218a41ce83c70106169c026815a8a53014c0c8418b816a22dc22b805509f200241ad8037007a007400881850bca19a419f83c105ce299c1e1818a857324cc33940b5916e00241ad84f908ae007401e803701fe06142f586b50a32)))) (q (q (ReplayFast.packedGroup 6 0x71c0d88a8c9247248c46681dc97770dcc1d54b9b868618525c6ce0f1bd92e1e0e981bb038a2eea48cc05b00e917fe14589188aa317fc2a84b85898a0ca25c0c13d04e52d1e1f1837108012d160e28b4c8ae336d42b84b43832a076a577c23d04a52bae1f8841895d30654573c28503b52aee5f581c515752b0656081d3038e29f2560cbfd038a2b2235dc6bb05312afe2348eee957b00c41534a9380921ae44764a7b9a8a04fa539c52d04f6154a533c52308c12996087817694c707f411586070bce05fa530ce7b077d0b0e23682c294bb2b7c1508a6e9497008c19b80491af1291e0a48d4d0aa128fe09e827094670dcc1564a2d80620602122c2450bc9284600b80748a5311b4294496981de25a40794a0b8d0218b2501c0291e3216de2db818093f7357c16d49f386de3ada4f6c2cd0192084a4f5c9cb00ce13443f949e985021ee24f3c3970779278e1df83bd06e20eaa4f0c1d103722eea4eec3830559275e01b8074939b01641d549cb80ce06a24e3ca73037a2a0a49bc063126d270648087ee937710643f749a580ca0e9c167499389b6336a4c2c9931309266e5c086df1761264e26f84dd175d26165ce84db173525a60bc832692b7091c23042f18a5a0bc24abc05b00b209ca2fccafb01aa29f20c8c5f90321250e268832a926f098c0d5491f926e137448f4937981e137c5ff4925870638b2491c2ff00ce0b3248fc4db17f923a600888e8923b01240b8491b9d0a3aa414c49198af6161c28f855e922717dc306490f82de03ba20cc4191b0e0a62480ce0105311ae635c806e91ef030410948f5841e134a474c01500e9238e0ae816901dd234617d8d8c919b0174166413182620a8a370c0fd0b1116ce02386390c8618ec2f885b30b421b82111c22309051b560b486d4918f114c6ad48b59b6e3a82457c5831ce122a601488969103111c44040b5888e02d2271c4b909c5228e0148180913b00b40c0447b86c211ea44ac44b1bcd223e01582a6910f111c4434889845236aa3a6c1390e99214e0e08852910b0ddc6e0487f81863aaa421c15d02d203d2416c44b1b35209622c836b1e0d204634b81c303a22a0a407c081092207a2364c3c905cd1a4622580310d910bde20b869105ed201e2c385830a26374a3fcc06505950d3600b813706991fce23782cc8fdb01840bb474d833609c2377c1cf03aa3a3236fc36906de2ea2360c2870516069a338c07b036a06c440946378826030c0bb45e38992110a1e8c09907a20b9a2e6c40f1cc116be0bc832501e916a605880b30b6a028a2c4c4fb046511ee07f8f14857f3c0c35642a18d0a368430642418c9617b205bc0b70822104c15f40b78b5e16a436f8241126e13e42c4863700460734226840d08220d6c0c085eb0d6a02da120c24104a20a82120c68308f616a436f85890c6e008c0e6844d0286178c12081810282179407c86690b99178e2c486370286090c2f145a98ce216a449b46718822103c6ce82410d821bbc1ad836f06a637144e686708ddf162431b81cd11ee17ac35a84fb089a28fa360c74d054119c620884130d81177622f8d2a8b9b13fc119833d1d2e14d46f2447b81fe03f423d86df0a2209022c4c9b111d216244f3867101a203a42ee895b008a009c1cc85ed0b7217340fa8f19128519c64d8858913ce103420983288b1326c447489b112b6137c0a3844d038e3bfc0bf447b8822103c07d80ff06b21b7a16cc3670a31090620884130ddd051e234846b08c6162416c88e30ce2247416086370482051c15042c1806e28ca120c46908d611ec49b82d911c6119c232842908621044201840f00420b046ba85e50cd21fb412086de8fdb03fc1b3833d025638c223dc2d911c616241c489c685b311a423582d908f60d6c1b78365126e212c36f447b8b1211a4235847b126e156c50547c981fa08ca23dc2d9005e11ec16046c5805e0a9431c80f901fa249223dc429086211ea16cc46908d61624214843105420b043a682d900621b7c49b836308f71b14152847b1c511bbe4c282d1121d1b7e208841312460b444f545898afa1034208858912020fda364c1cb030119d629083b68ce3104420982c88c6f1044209882505a2203a2f1c4110826269416889128bbb104420986de8583104420982c085b3156c16c43b593d2121216cc40d08220e341da42a1808a0034421887f0542231c16c844d0ce20e2472942d9808a210c15088c7001a178c44e887f0062233431b844d0546103c76e88a9089a0b6431c85dd0bc1178e0b288cd0c6e003443f844d05b222bc33a85e30b42223c351c44d038e27ca33ac40f008a210c15088c71dba22a42eec49503ee2222150c87f0d4619d44668637001a0b6422685dd0c820a8445781650ff22272150c6a305b2233431b85e30b42136423f82a10ace22743f688ba8ceb003443f844d0cea117c338c67111391a8e2478491115224cc444467590fe0114421800d0cea227401d88108ceb1134338c0310546190c2f7899303010a862ee86410a2e0a8231bc411081e13e427d88b51b3a22522e6c58d0afa103420984ed064d171635285bb8b3a36022d6c4471df916a61ba884a897739546dd420383fe080a249c0470d910fe632185bb1e3101160228671008a24cc1f3c09f03f50e66014863686ff0bb43f942f38c8a183a169c46b008e07040c842c188d6) (q (ReplayFast.packedGroup 6 0x8843ac478d851a08fc5c0478b8992362476847898ab60efa3c1c4531d55168e04485a28f0300bc1b786ea8eff02047644775804a20b471388688aa30efc5dd83bc84f709ec2a8473597420d8c5bf473388b23c5a394cb170a9e2c6a372c6e516dd1c66700829c820f041c091471786261eb22e9c6790ba51c560148eee8e173c942894207850a04f451f8d75040d1c260f580a503f51c1e1df834707791b660a68ebc8cbf39ec6f14617862213ba302c49f05f60b82269c58f0b1a12840f88923012605da1a6cde90f2a1c2c3bf8605069a0a0410f8e35053218bc315861f0d9a19e426984b50c2e102c34d852b0f060eb43c04617898a1e241d682910f1608b440344d389a63bea302c34d0f2a1dfc30283111df61c2c26184c1050238d414c862f0cf21b3438c840b0886185c14282371ac6201c40887348c2f0a0414c862b0c3e38d41a684b50e7a1c1a302c77f0f2a37a41a6871909a60a043ca8efb069a1e540d786d90816130c26084d5096a161c14c86330c56197c30f82f50886181430b82851aea04940ad46178c3e38d425a86170e0f1a6c14887150a5608b46ce87168c0b08ac302891305251b6620584b501720a0471a82991ba61c1c315869b0c3e14ac14886d90e111c66262872889a7130427384d303f623a40f8470b8e161e5c3ca84c50efe161c76c8281043e1e3420582990c6618ac0ad81290eea0a1472e470b8efe1e54262834d096a161c3cb870b0e660a0438c840b01720a6414287f48f2f1dfc1408aea8eff1dfc3cb4e0787e6381a30bc6170c3e3a140ff82929a6734cc149473d825209ec71547018e7a1c0238cc7330e32102c296869b1d0318ac14c47938f261cb2403ce931d020ccc28a88069db302c4057878c9d53078c13181dc9d1b137c26e8d269d07178c1954e2b923638ac71147918452087c3c84de9869a37a2705c73904421c1a6f4c77d14423a0a6f1c49709651e5628887948ad31adc2b4473d84521cf26e3cee1003535be2c7858d1d52378c0d64be983b6246601989189023161c2bd826f1c7a382a3cbc34d0e611e561a68ef68587014c161471b806601d2380c7010e351c7614082790e391dfe10f877e8e7b087c3bb470184421c02288c2290a211cee39d82290e791cee3ca873a8f27087c3bd473d843e1e4a387c73d0e1e087c3cb473d8e1e1cf23cac2210e151df60078ed88a23087c3be44d39d0607ec00a8ea0847708ec698434d9d0e14443ca83ad09a63a8c03983251df605e403884c50fe613041ff834d0b1e16340708d8d10220e8c6f448118b06161c6b747959d0e1444269807300e23a8c1dd83251df61e542d78e3d1ba608e474d47959d460c9477d8e8c8a233a1c40884c50982130c28884d301da3a1c4088dc70f2a2fa2288cefb077a0a142884efb896213ba6e3c0e909ce07ea408c4d31d0e3bec03880730962139c26287f3102237146e34811896213143f980a510220ef277dc4d300e239347438efb1dfb09d40ed4efb9df603b42774efb9df201ac0fd8be9024a388a77cc0e909dd204609d88109a9f0fc46a74ef588b612ca770c58f0b1a042c5324be98b1e1634750892317d13b760bc80c3064203d276ac26f03ae09ca491c0971d411fd672e862a8f2b04f41de44d39246125c3fa80f309ce1e5419084d28f2b248c3fa80f309ce0c440f181dd030e09d414287948feb07e449147958f2a1fd212cc12904b13af675e83e28f2b0884480879512361dd2768c0c306113af61f0834908013aae0118d7a9d53018c72647f58fea24043d5c91b0f551d363a68e889d4312840f84e9788de0b22487c15f121d04e605f813900d139ee21b8e7a9cab240472a4e8383ba078c1428e4c9247248c74346cf8e9a1b3a491c9231d053a3626084c3088638f411c8e1c9b8f20441de4db582be371a408c5871022374a491c0a5014e13bc19283bd124604ec6da492389de130c26289229d0703cc1928e8301de057c26184c5124636d61df83bd0b0e36d2741c3bf077a130c262858702de01846dac8111b6a0eac1b984611ba5134e74184d29cab39543e84e878f6e08843bc4e8388e2077273dc43909a539c61f18e529cd70fac3ef4e4d8b1e160c2c6857b1c991fd648087f49cc3127c1724e5584421dea729c3fd07293946046808b02ed018603082cc9c9b370c0d64e4b82ba39426dace8707790d360bc85af108602f4262858f0b1a161c6e9813b069a36d271ec38506e2201a6e2c15f1b8938d61408dec9a6734cc2b74e3180b204fa408c811075514462c3874d1ac604f43f9851107550d2e1a585129c5310fc22084d29c17057c2134ded823a0fcc6f3c2990c6617540ab4551825214b42a84de584de09b409c81a89b8f05bc07b4dc582de03d236cc22d1b39090619b82411d7d15b634d86d90ad936d674d81769b570b3430a45e3899a178a6d1c2851b4504ce36681330a2a3a026d1c1951af136762c18587068a14742894d7d8072048a6bcc23704d9096e2bd85870516096a288c511088535d611b826e8a6b00cc03b425b8a36157a099c5350266160c2c386790c32096a408c345077d096e1cd825b066608b428945538a56154a0e7c811039e1a5a5c2cb8509dd033e06781769adf0f8c6b5c167075535860958e229ab7061c0ed4d4f9b6a15ba6a6c281120134ae1b883e297370ef45cd83be99b7) (ReplayFast.packedGroup 6 0xb8417184391ab93e060978a3908ae21b47c0896f838a25ba7c0c083125200a40c085e50b361634022412f90da25bc0e280d5025e27c4525800c825f0714097873313a104be22f812e925310442098047009224a22c6c0ff01fa16324c6c00d038e25ba469c4fb09f216364c688d3143d15f62c6857d1e8e13b27bfc0ff06ce0cfe27c833e96f33dfc5bd836316f13dfe1b78365198d3df622e8ece9ef700ec054442b810206467bd842b085206440f44f7b830209142f2842f0bee07a26c3c44d039a0cdc721884c848b09140c04681939603346d0441b8836361c7a146778d0219da7bccdd309e53dce1238d62829f053c7b94661806619824dac5230885158e2b1830c86373dac4da83ad06361eba7bbce350f713dd626c87e28baf0d6c1df431b863614541f985d71c0d3dce0a6801a9ee305a418283e29c6f38dc14c4f6f9d6603ca2b1c16f07550c6e7b589b50ac60ec418d85170f71158e1d687ae8ac315842b184429edb131469f4f6b880a1ed27b4c0c306193d9e01e82b0907b115441e4f6381320b9a1a8c39f06e20f24364844106a13d7601d809101513d6624c849b07b53d5e19b88f89b7300ac484864f05450b7620584070112125416e4a4986e620aa521c017024527f62f78df493bf0e7c4dac4090f61242620584071ec5232e01a8922907b0d8c3e4c2a51b72199e203840909f20ce2332c0e70c6d1986048801a8a07101c204836309f236c46dc8338863719844da8a43063607444bd431b8a06277c332883d006e3d64465840b080a3d1c52484d9088e0c6c33385ef113a2422332c661136a3d640a188ca8cc319847ae42d58816101c24782d48cc3290c330883d0cce17bc19b89088cc3290c7ae86610b3a3d5c33286ab01f2140c4ef80371eb2232c15d89fd1e8e292426c84470f92120c0d78076926b0d6c6e847c9886211ac49a81d71a6a366412a87c913310aee205840905753d76521840508163d727b2c1cb11393d8e04182d69ec336e47afc407081203fc19d4f5d8636137c4bd4f598a06277c7ac8f349eb7167475f4f598a060e2c4ef42bd80920af2159c38b05653d5e20584090082017415e89fc8a0725ec521890909be102c20285029eab13fc11942db891e0b6a0c6c45903193d4e00f806e9af7008c05480d11af53d462f783368d7f0fc435f4f4f8e3e1ed418a87ac8a4f149c2c3825d030e086270fc4af1c3d0a0e03682829133026c44c4f4d8646030427a8da180ce368229dc53b0abd34b669681ac9b4311dc1664a5595062b0c52a8a9508ae00a43068da103092936526805514fd3ad622b8eb49e9703240d545098a1a14242c84f498a7e164428683aa9e8f117415740c5914a35240628d428cc70de4706450390f6140c18d463d8e3e01b43a845038cc618f2280c5030a02164237ec1d700f1162627d81010b12184c19e420981720822278cdfb0b2e0c9427886fc9e8b14e429b84429aa30cd46a8860e8b87170c06f4f4384520a727a0c31f098a3c862cb84f29def0b7c187441b8632106a705c09f009d1d161d48065059d0d3e1a783e28dfb03042d7422184421d1410f86fc8f231e447054e279c4e3c840e581bf17691bce23985908a23144477b4221845208843794f3f831608642688e969bb7006c6ed805b043130a60d881c31851018621f80609e7b3bfc6448cb506de2dc279dc36b190d22de3dd87c70e421f143aa847d116d389e63d8e2717913ce66558c8b06ca2dca79bcc8919520d945b84f35807a0ab2799c5830aee13b2798c59309e506d60da80471dcb3b940be4f2f891e3b126fecdfd162d3cb622e84b291eb083c6d444a1894223d26cbc4591b2d35d62a08d749b4715046d14f2b88a6228a51fc547147d272e23b89ca91a3127c46845a980fe16a24e6c05d13993c8661081b317ad27ae23889ea85ff0bfc3f94e27836e306257bcc7d18de2c2c5e4845115ee389c6fa4e0184fa380257bc2a310f600ac57b4f1f82f2109a1fcc3f905453c76009801700ed3c5601b89dc9e13025c08781509e0f01743f94f0397a23adc6424f0188ba3aca0a4c5c70291373e2378303119936a602d8b7e902336a45bf46e590221b946e74a8f951e1d6277fceff16ee0da45b34eff86da0dac64747958f2a37a610e87789b3f139c0794c3182f20c846cf4b87818203ba545ca8b170e07340da8c30938f11c40d344e189c20a72403c9c7100d1b8e371829c9bcf0dcc15848f588e223d261bc11d1bcd2b6e55581cd17b12a3e3b0831386261d6a31ac635186e303c0da8ada8c6b18d454281b7151d18d60e68de889c318d42704ee1818203c2764cec915011c5e38b87b69db3389c7944a8b95162a040db8ad49d9329340a98a5a9d7b2bd459f815317a939761b486ea99b70da475b4b87981207045dc49c7970e336c4e34e2b88aa3042700c2810ec937a65de81c1181d2ad655082a114bd2a3622b8cba95132a240e581b315192a265448ab49b3b07340da8c289b2f11442258c0e97771134229845919c92dfe23881a8951306dc5444a87836e3bba491c3771e491ba6374845708b2323a48ec4d915550df601c837d1e49201e48e8aa9100e29d248ec91d1b2e2ed248ec1cd036a3082489caa9039629d2434cbcd123a2f2a408cdcf06ce0dbc6434807839a06dc54347f5992a0bb464e479799163adc5eb47958e82))) (q (q (ReplayFast.packedGroup 6 0x20a618d882894330c6c50c4a15863628524c3c31b130d269e18d89a691df0c6c47748638636218a50dc31b1435280618d8a0094270c6c50949e5863627923d5c2810f551dfe014877e8f171e2c7b446cf8a821b3a6d5c43f1b553d561408e229b3b07246ce4d6f88e235ba48dc279123534fe0618d3e9e43087c14e41b5804606d274ac27d09c93a4605885c294ab295456e4e8589a2398273cc39f031538660488e189cdb139c27485009c8f11642258bd69c5714e423c470d9a1a13fc66242218e1a0882503c13d0a8e278a39cc7390452089c37c49bd937a281a713c4550549384e2c98de09b7b13e40188e129a6f164c2af453b8a760eda2dfcd370b7e36f2709c3631d69379610f82089b2f14f41384c37850230da6aec8fb09d91a3614082988ad315a43464533896e14ca6a0cbc919cb1ccc6374cd9864e0cc4490c0c3061d215e014885682db05b42c841e7806211640f38920945b11645164c298a7a09b25f6c64f0c1d2f96204840706812eee229848f1d220612215c02908552e0601184531476060253dcf5b0c7111462288d9a85ef0bdc7134879876e21e41d54a65966e2b6406a8cb493631314183495b819a350246cc437087e04ba460c53d04da37746f2475b95d61d82340c6811a8502e605c875b11821a046fb80791b4207d449448c181721d6c6eb8078913f0a4c73682988eb702e414b89b100ba01e403b85351cea3c7406080371e7e292c6d0847713d634d46e48edd0eb604f446c828703ea09342cc84610b2215840a888c1113e34fa46cc0b900f2030479f805d149634d409e8da11b9201dc01b8d6303da23640fa895a940f281c3b14a4b9cc61fcc10c4a398b220f4c50f4a37850e062205cc0b900f1287e284835693c3287c37b49338eb609c205cc0b90ea124a619184ee8f0b0e7c1ca475b88e6151c76540b980ba14d405c89cb05ee1d6c2988edd07791d6e14685470f191d0e1928f208d1f030c19180f4817302e43ca44bd894a07c217bc92913c224ca10ec05d1cf102e651b8323064a0c4429883af139601ac15a821d0e861d6c3ae8761017212f41f682f6843b087451c878504fa1a3a51cc21d0f1e09f4717893302520a1c3b94a378f2a164c2798a27898a3c1a512c4970932164250fc21f0e85033e72880ce942f10dc5134a0784521bda4f8cdb7088612746a149d995d61fba4e9c3c907f5274624b849d1bfd270e28f8460937b089c112872e936f2eec6cb8bed088e2faa4c9c9b709be264a4dbccd909ba33924cec17901e91ce639c82250ed526367318d4892ff00ac151496f83fe1244337800703d1254e36c83fc90631104418470d844e08743864705844a0874382470d844a1c324a3c02f05452506225846b0261236623b88d91a6924ce4948bb7037a2f92494c1c7185123ee263834c91bf15e42c384f291b335d4221438f88b20e3a32ec0c10431002600482ac8737030c26283231a7d0bd6295812b062e12dc05882f50cba0e6a469c547170112ee25d882c906307b4365437b86f620c2460c17701da01e244fc2e710da227a45dc4a3079e0b9a439c2f91b4121b644c8dc905c517d62fa82f9055e003c0088ee30599215e27c8eb49097167443048318a0a20761e4835690131314163830c900300440198e108faf07345254777872602da381c369111d10462088e468daf142c11e45fd887612ca299c229062e384a297c61f07e20a4c34d856f0dae3a5429785330bf91a0e09485bc8ca301ec40481bb11a9186e1f58e4e8b4f08dc139458d938e13ca0a5c5c7029515f60808f548a0f11340bf441389360b9a028c21d00a1100e53d817687cf112c7154291886e0b3a13bc2970b2e131c2c84191852a04d453281898a7a09ba097cdd309d902de0c8823112fe254c0c480b7025e276403d858f0afe0a5414b89d309da136c3bb8257133a092c0274191831204bc1f3418991be254c0f9885703120a5c78589bd025e276424788d902c906264a9807b0362237a0b2c45314763caa0a3c46b090504be4a9807b03ea250405b812f103a011c0dd81f910ae200421588de825f274c0fc88570a0e254c0fa80b71282237c1cc85e50bee07a4245860d137a01ec014812f00a626dc2f48609037a05cc0b1816501ea17d40a34165852e23a438180d913860be4172414781a208ac26a8ece825f250403d80b70362064205bc07b03fe2502028c27703123062022c3f10fb5000600088fa801b02042cd4001881a104c0288147001a01144f889b1106202dc226898d081a104c000849306320c5c3eb4045931a00340288045125627444608a07081a104c4ca8a37025e051e1938a16825f194444b4001808a24ac4e888c1140e051c24186a50d5a16742f78181066e000441889b113e21a9c1768165142d0146022892b13a200ec2be4045931a04bc418840f0826212c4e8804510e6281a022c12f1062212c4e8804508ae3ae451c404590da04bc418884b13a226c44f880450d063ae451c88d3005206042f68083080616342d38eb500a6014402685db02b6188430d8e850be60a42425c86d005211640c085ed0c82223c1ad88bb1472212c50f8365008922ee1b78363144a22ea097c86d005210442078929025e28e422b8f81140e24cc4a3808112de06042f285ed0c8235744e882a50b360d6c1b180fb06a6287a6aec40f0826) (ReplayFast.packedGroup 6 0x10462088590976f061c03d805b1c96018a53bc2391f9d08d611a82728ce319c45e48a7703762eda705ce0b01e90b8e04c82e2a02b018c0d4494581023e923f6c4f901fe251434242099b2608220c4c251048e1fb40c44933939624ca809c3bd0a8e15427d2c02912f9130e01a8f1d0245130626084c31f49244e03d89129d331fe474c5011887a362274cc9cb1d320b2227bc4f7030903c60bc80f09fc3053c1ee409d82ce027469d434f803622941a74fcd9f9a05da66ac14f1ec52f8e29e8a251fc12ace5598cd5039a2f8a7d8c2c510fd05260a4879a8e9709e43a54d618dde048a34bcd391f610fbe1f7875c839f073c34b4ae1805e2b822a1c54308f11d7e6b0875ea01f1ec43dc812b1ea936a62638da896232c445b68153194539fe3dc87b51cfe1e62028c7790ea201443cc4131806211ac0db813090671134419500d940e0ef2419c02310653f7e69d828c952727fc7ef4833839a2a4a176c49501120bb4419837e9fbf39d469d8fde809b054c02648c1850e236233ac2870cea230246cc59311b23a7c276855f09823e1a805c45f055d402600a81a49f5b380c3b0485f80023eb40bb41a7834e217c0d250079c5e1f92802c44b088e3232801c02f167d2a362298a8c9f2b3e543da50018e321ed27fcc0e71ff13ffe2a0826e9ffb12642b24ffb9b5e29841d54fd78a023f5a7fcc0e10dde34c27fbc091061d3fd610781d89fe708fc1258114823f047c00d46138c263aea254c581095108d611a8e9a8fdb04f413387ed076d37766ee855f0a7a06b2254c4a90a813f3600a8fcc9fe314241aa4fef82c605cc0774fed80c606927f5c7071fd33f946e181509fcf0e0c1ff4fe581d6038c0bb4fe38a8216427f0c2871f0e157a455c01511553f7e138823f04e52c7e14b85910432150423a81aa95f72bec1c78b1e9fbb37241944fb78e6a0dbc67148ab801e3eda208c41111551c7638e89010e4514ee29d83be8e170944385473795d61cda7edc42507793f66398891b0e25100e212841d075a100a7ebc50907291fc657587f0869715841a54cdf8a1235141aa454586c2337a2a0c5450a82110a7eac14f07c13f4e25185909fa33e1c1294fcf8e0e04527e6c019027d3f2e3778252880705dc1dd8403027e35141ca47d383a604c23cec79d12361f4a7e4ca3f07793f1e16588cd074e35fc0bb4fc59a623a6c04e4fc38afe163c27647858f0a0ef240bc707102d3f062c98f871f7f3d142af4fbd813222927ddc53d0abd09a60c3807b0a1609a451284429a570ff420085611a553ee60c3807b02ee34ec6964fb7802e376a7dac5810aee157a168c39f05a13ece6e4832c949701746d08a4a9f6304fc0bb4faf83ae383a7d6c3a7059504c622581309f5700dc71f4fa9850a3b7a7d3c25f1dbd3e967c384869f47244c0d64b019f462c0c2238b009f4711342298b389f432c040a98c089f3f2f540a98af481eb058c0b980f49f3b15841ed4827891e209a7cdc45711393e662298457176516de06c80290b6e3e5e014833493f7123c4fd45b59e3200342da469987ae05aa329c56107c110d60418f9285b7113c24783c309f21a6421a86530b4a0b6a7b7c0f51086045474d4f43838a1cca6ddc99508ba3dba09ac1350229172e6708dd115a901b6036827d0b963d0a189c7590dea1d5c7b483129a673b1c0e281c715b92af622c8abc80c7018c02f81768bb707341c7404d805603f46ac863901f21b84094856f1a661adc006804d0bb52df6713863b0b4236ec21886ea8d0327ac34089ca8e6b1cd47cb8ba706d22df27cbc35d06be2e0a39ac73517593e561f881929e93025c0bb4ec797b632e40e68aac8e9b0a143a64e7d85ca0b8c25183de80cb083c750400180020192379c0010de539b60008e6c819f00040674a258002289251cc0011471287e0008a1e8807000420146d780021b5a0c8c001032139460008f489b870004728450980021422280c0010a0134b60008d2c863b000418e450b8002142a6c2c0011b0935160008e7c9a73000469c421180020842489c0011b851bbe0008d448b2300042c84177800205da0e7c2750dde073c4894e599cb235626bbcd771ad125f6763897c9f2737d40148ec688db11b42f04f918bce16844764f8f80463bba7c6c0d70fad16b627c85ac9f1707b4221462785120ef2206c1bd081916ce1c18008881b16cc35e4001881a189c0004b8184ae15f249ec1c517010ba649e82e89f1310f4707433f80523ad216dc2db00160cfa543c02d150d103e13c87a4881b10342078e6b87e239aa29cc5390a6e161c70f850e9adb0ab4155800f1ad93dce77d8f788fdf09347b94315862a0c5c3f74f878a3e146c2214f859e62096c6e94f8383b601e20a4c12902913e062ad81da94170fac505414b823a052a3f6c52104a5019603287ec9bf3032c00d4a0b878a282c14c490793960c2c6d044898ac20542243c5870af6157a214c4890852121a379c46f0de519be2f8866f0b3607f44834dab908602726cec50d07960d62544c20f03f525fe01684fb1d6913de07e84fb09ed05b64bf802b1bf105ae0b5816c83cf0d740f3418d80620632338cd9d15110d161a28daa8ca319c4328480981962022381c4550e050f9e22c83e69ecb11347b249118712244213bc40d04ed0d3e0a6834e915b0c6c45649638636258a4e2c31b1389)) (q (ReplayFast.packedGroup 6 0xbb244fc0c104ea26747ca4831961a2d9c5e5802712f920466e489ca85db3af44958b0d16ce054c6444239847224ac6408c83183632141768c408e87306c0db8bca8e7f322c4958bd6842f3abc02d8ead0182085a38ac1a108851c165858c7902a62d92367cc6f12562f222fec4410bf919d623e87308bf7014403c45bf8a160b822d7c60d0bf624ba2d3c5a715ea235c5e58bc7179a2cfc0268bda8b4f24ac6408c8b18362c3423481b70e2915c60e68f8e89eb10e441842078a8e081a278c3c906f210e4173801908760d5a1f7c18712250eae203873e869f01444b44345843e16fa192c3751da50c8e2358a8685c312c470f8dd308f108ee38289e084732f345e78bb517a20bb45df413b991e318c5e5897f16cd043e29a8f1d02a234e2028c10f1d460c940bc85970e8613bc457858f098a12c40288d9f01ee36d405380bf1c3a3de41a783ff047238f2028c10f064a13bc0fc810f064a05e42cb8051047604ec2b8423b821e16bc05e832509de12c42cb83ab04763de2028c10f064a05e43a185af00ae20442778dc50962237c2cb8f7900a2169c09d4051821e0c940bc87431022371446f84f104e20142087c2e1064614f41f7810f014e029414386ce821f0c8c170810f07de243c51b410f868a0b84191853d07de043c4ab8535113e03942c9829517c60a1c27a8d630ce9227e17083230a7a164c1f7810f09e637146d48272868b0b844608323864607e419181f31bf60fbc08782e109de03ac14a83bd027a234c4e5815f06891b3e69d826e868b2e6c7f443238d9e12bc1708345121e0fbc25880f309d2367c19182950a8209cc2c88da1052a21fe1de8b9b1ca21592367c34503f60794170890f07de3a7c137861584ea227a1cdc01b1d3636aa1a2c3ef05c221fc257810f096215044ab86cf09d20a54273832307360ef41a2813d11a6185470f487f85c20fbc367839b077a07ec14a8d63027a234c7d78d7f202d1b3e1f782e11b8a237c137868f84ea2bac3da439b85c2043c3478f4d06223c746fd81eb00d60a54700839b024a1b3a347cdfb03ea13ba1f7c68f07de2304170468f8d1e0fbc494474d98de3adc5e4468f847e043c34781cf0d8738043ad468f8d1e043c17082951e3a39d436182671b421b3e80b8b9b02a11b0e087823f0d770bdc3a8468f89de0fbe25882e1095e150411f83ef048e34da27ac1a109e918564e58e36881f071c66843ef821e07d46fd8e010d863e52087c2e1050a043a1d5cdc511be3b521cdcf55200d0d161de8345077d057e1de87070c29043e170810f095e12c40af80a7014a1b3c70f8541033a38820afc10f096212bc1708295073601cc2a08ae7033a387c36780bd1aea057c6e2868f09d2139c2c88d8b03ea02721cdc4b1095e03cc4878d9f0a8213a47ff827103df0674134410f83de3be40f782e1014e029469d829509de078474f8fe5033609bc0878e1c83df23640f1807300e20b8480c81fb1e160e6c1de83bf147e151c09e87ef068a06746d0874d0aa211840f7434787c60de432941ef83de110a170c3ef02760d1c1708ef903c50b861f7813b03c60d1c2778e9f1f860fbc20780ed01ca0b846fd81eb1e9a0eaa170c34709de039407683ef00e201ac1888fc30276103c0ed81fb035a35fc0bb81250f3e38bc1704347a03a0fbc09d840f068e02940ed81e3030e3b7c07480e701c201ec46f83ab9f620ef21a3c3ef0276078c1a3831107de103c3cf890105c10d1e35d83ef00e601c41f7813b03b63b7c20788df1b8a21fc1de83ab068e298474d801b0cda07d46d546bb881e0efa2b8cbb703b5103e09d88d90d7604ec29c8d370a4212ac28a840f07da15c235dc3ef027614e469b84b11f0a148418887b507da1aea3edc10f02ed06e619a8e491ad106ce03d81b3037223522b4c9010ec112f62c88e7509790fbe3ed83ef0ad1080e023846b040515a609d85688fb71f6c277831107de01ac73f4e37877a10442c08ffa8fb70fbc09d87db0ad3073c2b447db87de1f6c80e8eac8fb704ec17b85698d2a1d6a1f7c13b11b2393409d81cf1c6e0c4425884af0956164c7df85150a421f6c1f785689c9b38dc27383110276164c25784b11f82409c7568e2b05ee02e47d64e378b2604ec6ebc4c109e51f6e3a587da827704ec19284ef02763a8c25583e504ea38da3edcded0ed104ee09d87b48ad737b43ed44158ad60a62170c7a50e7a1f920c9cea1002a393209dcfb703260b840fc8ef9082a0ef405380a509de24a474f8fc303ba03ac6d0813b075629847f542e185c2406c07942e19f6e064c20a806b03ae01c46eb83bd05c213bc4948e9f1f8607ec18880e501da3f1c7d8809702ee049413a8e2e9f6301cc698813b1a8a0eaa170c1f503263edc13a824b049a08fc170831112010b8620a88df115e210c6e28fcf095e10541de80731f8a3ec41708a6107be0f9420c4fb190fe3ec41cf85131c3d40a61f68418a04f37ec0fa8de09f6f0a2c0c94ce3812e07c266ecce31f6e337439a43ed882a0fb2812cd451c39064e0c9828c968f2d1c1fe50239a8a287a1f6c3ed008940860e28c08a03f1b0c800501d83ea37ea0c9c19320370c4413a89008ad315a420b4de9900e1d6a361cde90ea1064e13a85931bde10541f881931bd21d6a1a7c6c3069d2ede6f784f3176e393280cc1951bad405e07680e502ed) (ReplayFast.packedGroup 6 0x86a17bc38f14e9054600a815100c504863778d7c823f048408f42e399a22ac40e68be0842f0e1420041558a2e1052087c14f05c5016609583aa803b01e402c829700a21e5402c8295003a37644a8401d80b2235400e853500ba01e4074896100f6163c14a80e700a203441468549021e05544b881b70625043e46a809f016e08c40278031129e093c4bc84fb0dd639741b1896b06fa259202cc10f09860e2c10b810f003a14d4261835b00b200cc4ff82f70d1e365c6ec83fa8d1f0bdc087801d09860d6c01989ff1c020fee38b8c6e85ef092c08741558b2a2494213410f803a01e4073853507f603a40878595084e0f941d98059006627fc04f806b0d1e365c17b8dd902aa1d52347c10f00f2007407483fb04ea039c2ca842707ca0ecc04f806b02aa1eba1fdc01d006627fc34786ba821f085c08741b380a206ca087c079003a014429a805900ba039c07480d1006627fc78e873f1be22494752843b021e0bdc3a684270af20fec577474d8aa2404c2c38695062631d2087c079003a039c0748033051a043c213857915251cfe03c8051128a1cfa087c01d0a6a017403c80e71cea0a345cd810e87c7053c1f1474b89b232ca321c6430e321da23a3c295021609aa2ddc3970b751d0e0168bba8953161c25447358036042e08587da8e2f0bdc38ac38f17911c2e2c5857f0abd1bce0e3838e829b05341ee46e996ce0d745b746df8d92110440e46c38d32408a348c46b1839127e24f82e68387070c39942ed93360bb4489449f893e3f4a2fdc5fb1e79190e3b4876b06321be22fdc3c90dc90d4e1e4835283a307440e18bfc8ab314c476584cd1a7d15166428bd1194e27cc5b644bd83fe10aa207c40f17c10dee26c8bd88647398c708414980620522176c99b0dbe0dac691421d85f23b8c466420d852a3f8a07ac8bb0b2101de66e8be70e6a20941b68544803b17ec0d9820d006e27fc00e86c300ee01646cb821d1d72121c455807901a239d407a82f706f60c4417681fb1c22129c191892e86f70bdc6ec8558841b0dec1068dd88647380c3a5420d80f20c8c076831101ea1b0c4e181fb1cea007414a853d07f6003c01a864302ce08344008ea1087a12f40d4859505ee3eb2321cd971aea16247c488008b1307b438a432381ea1b0c4e181fb06f601e42a4801d1b8a0c8c2c48d3505ee1d1a2c4cd971aea3684499818b058a3e2a1bdc01d01ea31bc5858c7d00f2034478e874d17920d6c21a8c7309862d945a9836f02a631fc1bd8c788a8f14f4744420d841a05bc2a38c290432091c243454784ce151c129420d82ee08346cb432395ee1cfc4db858906462734586802917950c8e19182a30c8618ec2f785a10d2211fc2348bcc8d87085c00e8e010bf6169e4a28c7a8b131cfc4be84d917b2323474587328ab331f45858c7518f631c44548bc88a8f07b40d08f8687f739d44ff8e20879b09f43a84323979632040e58abe803b085c00e42c180562b820a4c029005a2b9209dc7190fa1007607a823f003a0a1c2a48275049a092c09d82c102910bb61d98dd0829301ac49a814907060bb45eb8b73197225fc63442ed8a8e15645ea413b80f217ec4db82ed06460f3409d85891d6e25a21e6c35b1e7a1b9420e83b7079a0fea191c07b12e20c8c46a42ed8e7e0bb4789897c8b1304ec75b82a717b6242c5e345598a8e2bd40a98b3e8a8f0c8c3bf43cd87460f3480b44f780ba0bfa244c3550dc90bb65ec892b1919007673a801d047e03d4035828d1c2210f47d788d3201d0076125823f049a17ec14682ed006e06cc00e42ed9e3a39d46ed85871525007603c8f1d1cea17ec07a8461003a07ec0f68489083a0bb2244c54112ae030414b83bd0b32234c09e81a111ea405c2448b1e803b17ec12a8079018226741de83bf072e151c1ad8a93003a15641cf84f71d6e2f6c5e3858917a51566737900d1622155638b87b489ef1ba46478bcb18c613dc5b340f581ea085e2fd81b38ea2089c3db40f580f2034407a81f50366085c22d86c30bf615542ac8a250965085e36180f5042e00d42d386cf88ba0e2c6ea45a793fe01dc02c8d970d9d085e78080f503ea094c361807901a2085c1ad86e51e7a37341d88400842f1e5c3858b0d1882020441840f5849a2edc7608bb7042e1b0c03c8f1d01a21524255823f049607d43a1870b0dca3cf42ae8ec301ea169c76686f3073e36725dbc35b0d8601e40688549047e092c0fa870b1e0204ea385ceb715ea2f6c5df8b3f0056396478c42178d860a1c03c81f5042d041e083870a96a731bc5b2836518ed2b9e11387e2950f020c7d2432388d606dc1918eef00522b8a3bfcb53184a25fc60b41b3909e254446a893903661dfa367cdd90d9d1d0e5868bcb18821dfc3a18c8a946f10fc1ac49e19a9e1dba4e8c5e306192736495896892fb2f444958c8492d300ac57a49458ea21ee423e87b68ebf274425946c383ea1d7c03c8e010d8524be5858bc918e600a4041897d18f524a61bb89cc8bb3176472f489f9b920c9a3afc1f50ebe01e40688e0116162f2463d8945187d1d7e0fa889f04ea01e4361c5fb00d61e543618dc9064e1edc11387650ebe0eb471a875c9227339c1b68ce08d871e54060899d0d86089c57587e2913f08fc146889f11a601ac80748c19b5e0fba44fc0790582092c2fd81f5142e383c6e4889f0cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x25f227bc3491fe50c36460830c892f322c1c78bd688df161424b8ef50b0a1b94036801d051613dc783846f1d9a373c2c1824b03f23b744218e71077d1c3e0528ff88b0b093403686e500ba285c166858503f23b722c2c06d00ba285c166801d05161f541d3839f074a01cc1df859904960e542c28d3f07fa0f3c70585908b0b017417c83fd029e386c2c290168e032f541c78c888dcb01b400e828b00da017450b82cf003a075c1668e631d9a204403a803500d6093438e83ad04ea0a1438086e50f5d1c063c8870f0e0214b40948517148d20764bf8c84902301b402e8075006a285c1988ecd059e10741d683b111e201dc3d746dd8dba3a123eaca171d951986145801c87730cc469783b88b7723043308308877300740eb81af190a307c6488bd10faa28b41ad85e50b760ee23f8c6d10cc11fa60d78a388fab06bc4bf47c7852e14423dec0611dbd1e6e1de8a610fa91dee59f8eb716cd05460a881a88ed3234c74c473b865e0772030cdc900c1032679f80c9019a0b2a030c0611b4210dc4f646f581fa06d2360c161084d190e3998bd08a67263478544899a5a077220fc19700350c5620f8b708507074c0e38a80842301844e5415599462ca406a8ac6817f107403b406d849a01b2026ca3b009a054c5b3404d849608fc37a892b15ea235c5e38b3f009a2f32036c1f9062a12ac13a806d0f1e03cc1888155017e1cea0aac1dd050a1e6a036c64302aa285c2fe81f503f20c54255824b00da1d443608211084101b601f8dc90a6601b41d98211875a0a0a036c9bd04220ec414381ab00da005c2444211937a09d414688b70776067c37282111e790cb60e981c714f105560aa8511035e061c0fc84ab05160a141258fd908420d6c51d832d0a8a035c17bc2f7153910867bb87ae82ab061c0fa81f9062a12ac0ca8dc908420cac0d782750516092c7ec85450f7a055451d877b075a035c8074421862a07d46e481f9065606540d7818705163f64210835b075a1c6406d900e8843061c7bb877a883f29ac06a8aec8423108420f83ff029e0e8c1d08210817f05e407780bf0ed11e6e0bc818700f6238c37c478f82f22e1a3bdc7c712361e6a3abcc87191e0d7c64440f5883e03d23a0ce630cba0caa36ecd490db91cee40387950eb220743a047399b9222644ad47379e6e0d8479d461583ca185218ac1f506291c66521877a8df72f2c64581cd15391bd65ed892b191d1afe814856a8c87077420dc8070ea10c560fc8314865f3ea44e5432d8622150a18ac31501e60c44255889f027709d472a813b0e321d5a18ccdc901820d3a18ac24d065a12ac13a824b0c860c5444884ab08021bea18ac2750a8a224418a832f08361bd46e486e51e7a201c4e98309060e032c5bf4315862a3bfc71c431593b21cdc35f8319062a201c40887e88c87092c19684ab04ea0c4476186430df60774145828502f6061c4b0873b0e1e187438046fb8e720bb43b986fb045227823b9c1c703a63b22321c32d1d860c4412584ab04ea3cf44e087371562190c0ee828b050a05ec0c387f109c625843c7861d0ee52ac679e804512d12a4e1cf8dcc8d972f6c3998c8e80c337246d086cb00c2084a196c24d06b612ac1258331065a372438ec511138d0cb6198832f1a5e0cb40d7828b050a1dec38e8a4381aa2bea51dcaf5071e2c3251ccbd10e663212196c32d138f34bc2a249c3830e01ea3b4ca1703511be650b8d2c8d7f1da43b586bf0df10cbe299832f1a5e266e5608bd1194a0734551497f871e2f424becbd50e6632224b4cbd5196207345534961970e3eca3bdca7d1d6e2ada02fc9cb034a271c02f830e8eaf38543bd46f58dea1d6418c87568dc71c6437187e29183031c6fc47c5861a031c20942838f721c7c3d889450505150e3db8e150ef10f2e162854284230f2c108472188d6091220dc7c30f8a106c39047e187ce115c2268ce68fab35ac1ee472b8faa1f8418b872a8eab23040d4406d8f361f143aa806d0e41207625c86e280db04a4036458b801e290a208c5810b0e162c20847d189363d8a251c4a31b1919c640e84ac8b7f07240ea8c0887f702dc39988d48593024c7a441d983b2165c33887d1095e078425882c91f7e3d142df831f09ce376414a83fb0a020b822dfc2c903b2165c6eb42c98fa212c40f084af0ce207642cb82c9063e139c34a82950a8209b41fd85be85931f4425881e10ce207642cb88df1ef235e434a422f85920b2c21e822e8fa307843e8495787620b2a3e8c8d91d3e076433885970d2a255c13682370fa1255e34a8a3f07751ea613c87a8926b0e8451c493381aa2ae21dbc71f043e1de20ecc1d90b2624cc25884af1f7e164c02884c11f0e14841db84f292670764497c59300a2244e5c284ec876f38ac19482c5076d07660ec86711f921a52485c08b1fed23d65518bd1194a176c642483180a21bda338c1e10ce21d42412c0510e3d1bee57586fa903b359415147f99a9e1d8204ec16f0139025604a81768fb70a043f247d194ce04ba3bfcdc301511d363cc891b0f711cfe2298a3b03091c5e26385d88dd7003c1674151802e0542361ca4f00aa2a92299c6f50ea614cc3ac46bb82f23b821fdcda107f51a3e02883288a6b29d4261ceb715391056361817684e3150413843fb947e0b243fc847304e10c4e26883128757035c37a4313819a) (q (ReplayFast.packedGroup 6 0x77417b8547065e3df40b0830f069d0bde14286f885b735b41d688b0829b125c17b8869071e1f5c64040bd85160a1405e80eb01c607740c381af014e029419a83211b4205340fe81971c3a351408581f3047a37fc2c388d10a2636dc22284611c5a0d6c068841d05b61b941a38bd70f3a2f621a3ceab0092326464b856719250b6e06885a305b60d1c26d8a9515062b0c53682a115b90d1e5428ac514ba2a5a16dc2db1af6182c26d879118062f0c5fa83c30b5d0b6e02482db19e233b42b38cf285b7136c3f58bf119d22e241508c54829b0cd405e8285047e108c20e81dd0642368405280a701d6038c0d780d103e6053402080630e8205c638e841d0f0605c47168df106b60dcc21c87d5068e2ab454f8aab15422a9416d8aa6868f35ec1a3879d97b62f345e78bd305b62f520b8c93305ee05c46bd8bca85b711a416d474180a23a1a305c3471509168e028879c868f302c5a78bf7178a30145ee80210b45053670e81ad1f4635146d784a302990cd605e8051064e0cd40f98dc8866b0c4413a900100a2395211ec583041f07cc6ff40bd817a077411f820f10e607740c58397032e066416682eb03f62e1c0bc81fd051634a448788e3035e03444488fcf073e0d6c11e803f05520e0c1a38e6b0dea1d0440883350c0e2c546a88c9a8c0f136c11543358c16181c2dc85e702fe2fcc19a8afe9023302c6928d1b15ae2194664420f817a2e1c0bc828b00a216640fd80c1047e243c47181dd041e0a2c44883bd1f9e394411e88b5055200fa0c9c5091fe502f60ee832f050a238c0fd8f0b03262484408817901de34b405e843d1c2124e61cf8d2b072924ce20e8f3c916f113c2238cb8913f014432d46b98d721212244ce4b0911215e05e8e10908710e44e846fb9f422d32272c25f033e4094289432d865a1bea04cc2fb01310f66187809981320f640b5427f8f721de44a287b7097209fc272481180a20c9a3f8cd0f158e33ac3eb8bfa8f231e442278c091d562b523f5cc1315be1f5c67a45e395ae302c67787d71a41096e12d85ff0bc51f8678889b28fab026417243b5876a2aca1ecc3d905cd1f4e064873887ab39ac6514313809a07ea10dc18b04360c4c74b42e9822202641ea82e88fa31d04607844f18211e0e5548cb70f062f5a3c8cad9181a1e0c6924741889a11242238c128e3b2a345ec844717ad1bd65998c091a4210d468046e5952229d455a8aac8d23247c1c78992865b0cb455d464b9c8e2f2c2268c8a8b8b192c2e28a2d0bca179c2ce85a10d2232546c08c208b8b17145eb464b9902306c6c0864b0d5623b464545c5979a2ed42e288ec8d23120c47686908dc7065473145f99cfa0f722b5c36906ba32ba04ec09d0359134e2fc8bd0881f1014204840b0fd5074626981d1081d134e6528bd1039631d208ac401022a254a24ec3ef0359027629e809c8347068c744440d8896103223cc18700f613a427381ef0dad0c56532831506de134a049c1f119c6024c7e643ed87da15aa210c59108f215820aac155093a108236ecca906c632d2360c1c703a6296a2dfcf451a6d0b8e17185bf1592072c53e45bf83aa07245fe43b58b7e2b540e58a80840711341da41bb8376080a206c0250819197e0de896e8c1b1df43f8454780a2378a266c2870a8d0f2e26683ca8bf70a1400e44038766100a0c4c2870311161602e8fc68a8703ac7f443478ac20d1a101c4db04050b6e1af82da881b11ac20644f5804a1f4a1bbc3771525134e4998b20893b036c06c8a52813b027413740958fa20254209441f832a28fa208cdb71a850d262bc841086132fec6898b2910ae3422022c3f300890c1e65a854f196108f60f5841e81030c1c184857b0d8101b60408661050e01b4026845d069215742ab82af00263df425985fd093a289411e807b1272204c4ae888b11aa253c04486f486930204143828b009a117411084b3142e17f427a8f4b13e1045600c811506920b9a02fcd3512b6017a25aca5f15c62dcc5b48f8d167d020625a806d009a020400e8995137a0e0c3a88969018b25146fe408181020314026408181020a14026845d055e003c50b81ac8103013404080c59e020772040c04d132a08a40eb804d08ba07f40d784b500da34a40fa8dc90966378c062848b0706134c04085f70bca05f475e44d396b62c1c0a98c46810307a43068081161d12d6706804c88df33e45fd8c591a260a845cc4421954e035c58a43e799522dc41b38cb484832a8c5e88c9104823292036c2b3009b01b400e824d00990ee6269830e8737004c508413b8fc20f9c5f7844917d5013612581f503f204ec2c3806d0cc2075c0d7846f095609d41cd83b9069a197c11c84211b8a3b744f1804c884301ac47485fb138d0ee647b8585047208a638f82290f6d0e6e25a84ab06220e6c1a6865f07720c8437143b9835e0cc420e8f3d0ef61b74380439b91ee250a10ac35b1e0504ee125806d0cc2075c237806b042a01cc32e807107723da40fc81f5047e108409d871d108637147e78a610cda0e6a09dc0731b8a12ac7b781790aaa04ea1dcc06d042a075c32e83b8882b0e8c1d0841487730c442558542842b092c03681d708de1b940fa81d7042a23a4330806b0a220ee411c85fb89360b9c2fd87af0e3b0eb480746e589560c443a085428dbb054c51d45859cc61b72026cf3d009a) (ReplayFast.packedGroup 6 0x1074347865a824b1edc38f83170f5902be0fc804d002e237c257828b050a06bc05781dd02660efc1de835b072e053426281250496202401f8cd502e20c34383856282e30a2c1de81dd0e7611dc1d38e5f14ee387a0a6c1871e9e368412087190e4e1c4430e8722826707740c388df115e09d42cb82770b2213143d687790e3e37946c98f20824b26c4185873a815f013400b88df095e0a2c14281af04ea23a40eb812502660efc1de80af02e2229420984c50796298470f856302f614741d3830502ee0f440a64171802e013446f80af06b622bc40e8f4f079626c47b68e1f1d9a3dc428e8e528267192c46f88af09aa06bc2cb82770b223dcc2628a27114a171411c87ad0ef21e643dc81e502ea04cc300412583ae23a4026801711be22bc77d828b04ea23ec2798597063a0ef4057823f049a07d436d8125114a104c1e5834b1c3d04961de81251e9e0f2c4d88f6d02d224e2092c9010f2502be4948e64802f005c03d8187052a12ac0578f0108ba0aac0ee8807024a1fe2057c171002e01ec0c3831104ea02bc00e88070ad105c600b80af083a092c02781711116054c4b54171852e08ea057c017035e0fec14b83b6802f005c780804d0dfa19842fd831104ea07d436d807900d615140b8821f015e170a0b8c7130e7a1cc200bc24d03f2005a092c3b3051904566348a99039a2f1a00bc11505160a140b88016822b01b427484af002e04541438557024a0ca402f82fd01320a1c0bd8fed03ea37da092c24b022a049420e83b30342069c3ae86f707e60c520d3c77305da1eba08ac06d002e069c27484e7095e12c4146820d04c6045443f41a783ea1a0208ac017049601b427484e7024a0a3412f841d007e07d408a823b03433cf431e853482a31ce480482e6802f092c092806d03ba09d40a881a10aae201c3ad84e709d20c7c1d983b10eba02fc2848ff105c2005c4ab41a1896212bc0ee828d0a8213a4273820d03421e341dd41a1895e139c27483951fae0b842b2839f14c23f6c18f84af072a3f5c1d682e10aca0b2c1eb800082a309d420e8de8824b04940a88285051605c20c9cacd00aa294a0b8c1870e990546092824b00da12c44a58e0d06e60d6c7a38011001e13a411f81f50d02054412a828704c6404c18f88a502e207f40c987510342074c0e38a4c834329540e286fa832718f437241718eaa0f043a8823b1d8e05c459f8b73039a297a0b8cf9f0d0a179407c86690dc235546334151851a069c1d98fdc824b01b42588e0d095e0c440ee8807047e0544143854104e604943b2863d1ea9054613a828d076615a208ac717034237dc70f8169022904e657a8a4f039a2c5a08ac509026901960328115017a014406881fb1e16106c4a28b1717ae327421a8cb680cb045405e828d047e01443c7870903f6238c487859903da04e401f84610a8209cc03285890326176209cc11503f607b4028878f0b32243c47180bd051a0d3c73184d104ca06842c8815107fa100409c856082a31e3c1df80bd051a07ec0f6834f1cc60994028878f0b3213442c881a1121e238c38480d1027215844368e6b128a1bd209cc2a91b5a13dc2ec4115817a0a3411f80a701c603ac052813908c205c408a80bd113e151c1de8a071396234a08ac0bd00a204543ca8f3d0f5d045607580e3062202f402883951a8a0544530834306423a6408a879504fd045602880d10f2a04520b8c1f3047a23dc6ff826509ca36da09cc1f3014a029c05e828d047e0a8409c41519a76150a09cc311017a09d409c89cb100e1da42a38568827302f46f88fdf1fca10e421b80e300a20bdc0a8814f027209940b885470b320f620b8c14f00820c44028841b04fe014419380d102e1106e028879482a303ac0a8841a85ef01442c38e7b0a8e1542150c1f3014a029c05e828d11ee3f7c0cf8fe5029e37fc46881fd013e01440d982a105a21d4423e82f6854332e464e8b7317ae0a8462445a38b2209947d140bd849602f22a3c17901860c8407b434f81e60144193834f0f1e215a2a2c7870e7a1dc2148c291055d137626f874a868f2654026433580a236ec02640bd847e02f218cc45d00990bde30d87ce85a3186c3e6414d85161e1444841159e7a04ec0a640bd85160a1405e81af01a20774079818703f2045419782d105ee10041ad83830276053434885a285ef077408a832f01e607e40c3828b050a06bc06883190276168c1a3854505ed0c6618c827506e61afa18cc1dd1c9603cc0fc80a5022a0cd418c832f013e13747b48e690f1513762fc8e6b1c9d0c66197818705160a1413a805101a20d347b483190bf20dcc1f685e309ba37b44dd431980a203447358318866b0cbc068833509132f445518ca50fae324219ac0d1065e1fc4735828b04ea0d347b483ed06e617e2168c1dd065e02f407981f9030e36d47258e2505160a140d780d102f2122407b84371d363fcc16883350276168c1a38545029a1ee428b86ca8a8b247c4c2899313e63a321a3c0511d0e151219ac37905610b460688de702761d0417b411581e607cc05281f903ba36d47258e2505160a1413a81fd1b1e065c11e8dff1b92006c2658e611fe6045436c8e6b08de0b4465a8b7117aa311c1508c9a85a3363c0288e6b030e0344168831995d6178c3f284dd0f550bde79e814c817b02f40fc8051009a07d418c845d11c6))) (q (q (ReplayFast.packedGroup 6 0x28e0d7801c80db020c79583eb13f5007e5bb801f15e601b406d8b9f176226545d984db03422d42036cbb1003e2bcc4ca8bb309b6074c0358003119201b4170875880db000c392401f9762007c06a806d172a020c05185b90bda0cdc5a8406d9762035404f806d0bea2e2c3eb8b5080db01ac0018b9f01e6137c392400396a2051c5c181c5172a01b40018a7109aa12b20e2c00314e22ddc0e2806d1f32008c0c085e90d622ecc26a8d68895b2ec4277831d0bea2e2a0a3cb7700063d0c538406d96ee01b40018a7103a62ec2036c06d15e62d440018a71132a2e0c51685ed0c8220b45d8406d800601b40ee814680db01b40a3c00314e22ddc06a883080db000c5388b7700a213545d88b51063a0cdc5c585e90c120354036400396a22ec4001805b16b201745c584e7008213547808bb3036e11340a386a50d5a1aa42ce85ef0d621a9c4518d69095a0bac5798ef11729000e0018b8b09ce00dc028807480072ec45a8844d16ee000c2238af3170600a41cc85e50bda17a432285b90d6213dc780841b176513de78084ee80072ddc05c84f716a22ec45138447170626545d984ef0a1e0fcc2fa8265172a0bac79786af0d6619142f78003030513de5d8843116a113d64ee8bac89cf2d445c18bb109aa2ddc018844d038e3e440c144e5802e078a0d0c31d127a06845c5848f170617d45ca4493839a008c0c08d870bca20dc7ad447d81ae1c7a223cb51176210c43994435889a13646a381648863071c5bb441b8bea167c5ca441385f227da1abc49b07921b24302801906ae287c21d84e91d9d0fee1cf8b2a87e7165c6ae43d787060d2e0288017015e15fc2c784f285db3d141de42698a7e0d2a118cd6304d228fa0d0c02505d9048e04f86570b9e027c32b8231016e0f5c01c83f3145a179407c838f00f60d6c792812304961f8407d81a1016a2e0451541a1806201ec1b181a113110fce0d7801d0ca10f6615081d887af0f641eb824f135a237403d881912a2088c3bb43d7852a0f5c6ec43d9803a0f5e12783d687a300e409183d107350f5e6ad807a87970f2c80b43d181ce038409083cb93860a821dfc38b1ba10d3e38d805b05410d0e06082388653165c6f742fd819239ba17acd0f158e2fec2ed8cd685c302f40f142d99e1a026c39a42bf89f20b62122ce1d032e1972115c7c50cd9087e00e81af0e6507a622b80230392060206cc84d11da218417a8ebe816b0d3c65f80b5184e33342358bdf036e0364662865716f600b463682bf0d45036663680b5184e2f7c0d880d9199e114c0f485e5031a227465f865716f507a610f8cc304562f7c06c8ccf08a602d461381b10bee17c43348529198217d446782f9197e313c0188491101e07a458e80070016365412283c1045e10c41cb8341073e331a115cbdf01b2333c22980b5184e06c41158b1d1e5617b42f485b90d620b8466188271f2d0b8605a8c2703fe14cc627422b816a309c0ff81f3189d087e06c8ccf199a08ac5ef80d9199e114c05a8c27036205fa105c4531aee063206ccbdf016a309c1058cbf031a17942f880d9036233341118aaf043e07dc0ed8c4f017207fc2948cc0844711ac0c685e70b4217942f8845903620b4c11184928417265406ccbdf163a02d461381b101b2082c65f8459140607d4627420b88ba195c4a58b7b02a6332a06ccbdf016a309c06a8aaf1e0232fc0d8838f06b6034406c8b790b16399206ccbdf016a309c06a8aaf1e0232fc0d8838f06b6232c5bd836b1d86332a05ac0b5199a31b406c84db065102d66668c6d01b2137c66280b509aa03441958dc90a2103665ef8c6d199a071c22680d91e2e32fa06cc0d9199e02d46368f01155e035417e40d984162f7c66680d919820c74557803700b63c9c05a40d98416036466182e106862aba170c20b00ce02d406889d681b3019c05a80d118da17d466280d901b62c74557803b00e9082e5ef8c6d199a071c3998cbe816b333463683bf199e02d4557805b030e2f7c4cc801d03ae32f41e5820b0cf62c72105c4db038e1134014839914060b840b285ed0bd2153424685b90c1215d405186070c0601fc10543cb999a31b41df8ccf09b602d45578bdf038e265c66284ef0796330445483150e4a2c743878b7a879702d455781d7199a31b41df8ccf09b6016c5ef81c7089a11dc1678d6314c63b7a1dfc0b5155e0d3c7808cbe869f33346368bdf038e1cca1a1cbdf199a31b419b822b8bd21ac479740b5932e01ac1a181e3017a2f7c6668c6d0fae330419b85e70b4217a43588609038e01b466780b5085e3b12036c1e300da07f4197406d84561354036434397be333463687d719820cdc2f48609038e272c0fe80610c0e0ca60fa8cce864f136439f431d889a07347c88336862b11347c8889c861b16e46b943058316358c3de42ed89b6111c27a842f0ce1087e10f807917be075c66682ed18da309c35685ef031a0e6465f82fd932a2c7210fc051043d0bb61768c2705ef075c00e42ed98da11ac00b86a319890b8679581650bce10bc78d42c185560ab421b86ea8437086c4ad42a98eae15ac36e42a183b60072081c1031fc909fe0d78273803a073a132c68f064d0906113827d053908f618f8d4a847701c400e4239803a03da10fcf010099083614a8694834f052416041a184ae17ca0b8c71518dd05361ae8abc8267) (ReplayFast.packedGroup 6 0x5e4113820103ae02f20cfc229031e0d24574819f0b2e0d2426383410016063c117819f04660a541a483f303b6078c257819703320e6c2218e6508f239b4129423389620fca0cfc22f046608bc0cf8297053218ac30f8349031e065436d82d383ca0a4a0cfc22f0f3e067c2cb8349053218b435b8de1095615ba14bc18f069209d45a1879e833f0a54188822f09aa067c14a818f06920a5c39e87a50dc6099214bc2950622353214ac18f0692131c2798597045e2ba43cf8233048b10643da4233831e399c39e8798845f063c1a4828b001614e47098593098e157c2808e1f0332076a109c18f06920a240ca853d0d1238cc0d982288403002c1a482290182063c10081ed04261bbc08581db030e06647e8874c844f14742918164842707ac6988b871fea0912100c18f04520d240608213030e1d340f0c00b0182084c0cb8dff0996133c2ff8f87095a07ec38480a71c3a371c7e541b38182396c0ca874703d619746988ff4833f17443f2418f803a082c005818f036615241a48751137a030400e828d03c2363c0bc878f0362067c70e86ef049a07e403241e1831e08040f08275083108960d88750841b0074105c1cf0ea1063e3a88051031d08061f881e195ce1d820d9c1b30eca0784112873083c306cc3b28051044e1f9a0d9c1b30ea226f400e83490b26131c1a081ce837f12ac30b416b8016234417c81bd04ca128c42f83a5084605aa0dec2f9045d06e65a28a6c836f3c2c1dc41b1835e0074403418f844a1c7a0c6c4351c863caa098c4d9026105ce17985e482c713e41b3885a8227002c01d877e81fb32942348c9081f30a043d440b988a6113465b40b78bd61ad415f40899ece10ec442407b8b8e0512029c4950111013e276832a80170a5c1a4807b11aa002c0db8970801702dc4bc800b1d72014c2a4804f12a201ec0c3829503ba0a32029c07b12e211ac46a844d00a6222c0278951016e25e4121894f005a060c2f385a1090217942f880fd0016117c0c3817302c63ae4752855b10260774461884f008e0b4c37f800d111102de46a8053111600b4005807b08ae25c423581b7030617ac35a80b712ca044c4a784fb017214641b6896b0cc625d45dd82b112b902e62a48053111601ec46a8971036e00b40c185e501f202dc4b28113129e1b840278951052a1cf414640b780f623544b881b700a6222c01681830bca19a400584f906ce354c1e083eb1fce25aa029c6570015013e4b8804f129e091c027894f00a6222c089896512f211242a782bf0d8e17bc7b288d480a709d403d81870492076c0d8404f8016013c1c9807b04ae06fc13a8187052a25e4385854f03b61d3a027c22d04ea013c0298252809f013c44540539d72002a027c1431025002e00580b712562352005c04f040208343e3829700a63c2c0f2818f016e01ec06881f50172136c00588450416260a005c18f09b60a5c785807b037a02dc225802b037223ac0c68fa5118e1794003800b091619ba05cc87512062a1c506405380a609d4100405380a608cc49f4053831e01ec0de818703fe08cc0ed81e110aa237405c842b00a62682119c313041b163c2bf80510681080603d81870542078603d8187052e07840ec8fef0441013e04f804e831f063c128818f00f6061c12581db135a06c6385820c831f01ec05b897111fa06342f280f9117a1444015818f13e629020c7c07b12e223f40d887ff0a2a091c126898f135a03f412b818f0466080427e81530ad91446027886e89af112c72b4123808e0094225846b0d71013e091804e897f1414442448d873e20821a9c54f03aa21321a8c047001902ce1cf80b2810b113c27d8d590f0218e4042863a8113022437842f18a8e02a2059c37106a600641a8408581f21b8427d80fd06de00bc059829309221784042851108ca0bc2042c043010a166a059c52d025203f401786230c4a188430c86cd02b61a843628a730166119426b848d040a12fa288c6830da629ca287c72f0cea1bda27bc2631fd913d654d8c6f18e231ec53d882c89cf2cfc2738b7289e3027c0358311107d139e0d781cd003a297a15cc949086e3b32158c4f106f20ac400880130dbd041622982b8820735f408281030da112ee3fb8f7e895b01443af444782463fe21a1c343171910ce22588ec8437033410d44118246361211ec5970479069e14f81a68633031c77b41ab89620c620d2c1ab087e10dc20881a488631014297441b806616ea1f4c9351fe109a621f8268876f2fa40f143498e820eda1a0c4f3002e13b2176c0511e9d09ee1a482ec838b3c2c7f041a18f3e35020b2c0c11169051e011802d14d104ce7c181e081ab0be4099401f905a07042358639097617c413d88528007000c2238b828007007c53880d515e6000c06dc0e91441000e5cf8bb101aa2bcc4ca8bb309b2000c3db40d5803e29c45a88037176203540d781b713fe2d6206ac0d5173e036c5ca8bb116a211342db8b7681b7007c53880371e022ecc27a8bb116a210c45d880d5173e136400f8a7116a200dc79588a902ca17945c58433092219a402e8b630136006c07d80db1baa10dc7658ecd072e2e9c1a083e90679036e219835b06e61ff45d340d5803e29c45a88029176211347808bb301aa3cac2f285ed0bd219142dc86b108362e2c5a88f2b0bce16842268b7709b623b206ac01f14e2)) (q (ReplayFast.packedGroup 6 0x3ac10e816b056221644ed89cf06da226c47082dd0bca369216ec6451c320b544df42b182d608741c0810503960f9c1b48363146a287447c8da50bca167432282bd05aa11d20b5c38102d63adc0e583e7081a23e20b5c381039605aa10ec38103960f9c10e89db0ace273a10ec38107ce08741b48363082620bc4658a1c843b101407583810396108451a882f043a22e447c803105623864502421d83960e0451a810507ce00bc1588a05012208744f782dd1461108620281cb07ce10842b3883903960f9c2b380eb147a00cc1f3802f0ace072c16e8e3f13f110862028449089e00c4210444f820a072c1f3856705ba231441c88e513f111260e583e70ace28f2210c1cb07ce10362b38904880b0e0421040eb870211242028381039603ac0b5c9db05d2273a075c0d507ce1034075836906c6104c4358a1d0072248a075c025020a0f9c21082b101d6038c2b38a0502d627bc15e8d711c4d10360e588c50396035443b8039081a248c514440d87ce072c51a8369004a11543e44405889e050c227806b00a20e040e583e7081a276c4e7899f06da02f44aa89d50812101426d81d30ede1dac1d6876c881b00841f38117082611540e58407054e18e42ce8669057a3dfc23c89f9145225dc73c8931081a28f223cc3e7020a0ac42b38a1d08eb281400089ee889f0e04224c105084203a41be442187ce03540e588770ace21aa1c3c38702050f2625d880a87030d54082437d814e20521bcc4bb108d0ac616a864f1b61041606a83e710c60e04082837914260ac44e2836f06fa22b21c8c35b1c590de61b18925138904161c080d510c60f9c08289c506f2284c33386730bde38b41c888ad0d0a23ba1bcc38101aa218c08289c500760de4156410587020f9c0e58a1b089e101c4778031020a284c15386390c8a0b5450083c906e21f62082c03102090e061f381cb0892286a158c3e701aa218c01d82b1115a0ab420388ef09761082158c38b00120e0450940d581aa0f9c0e58a1b056211262b38a14856303541f381cb143623bc158892b13890ac623a8a1305621124500447588ea27142b385b3142911d6015850288bf159c45c438187023cd2082c1050ccd112620584318c1e27f432c440f814e259a161c40b08120b0a06ac0d508620d5620e8f6a81ab0354174c56707cd03560e583e701aa276c174835b06aa28d41b6865711890d560e589050816252c4ee8f15001210ec51e8013107228a41aa8337073e179442589f885d3072c06a89db05d228d432b815311890ba6202841d07061f0a06ac3e708aa072c22489f901aa28a41cf8001141e0d5c1ad8369109228d2000c39f05f20b2c20782e9084a000206ac1cb089227e41f3845506c60d5c3338a0f0b4a035431f8703146911260e58a3d00560f9c22a81cb080e101416e8db9107a0da45078a29146a0f2420e87de886b029c4aa4431814e25b2215c37310cd10861b98a1286af2424327888e8397029c0e541bd873e06f216ece2703ab35c415d41cb85ba0f9c42888d708ae00a40e5896d129a255479489630bca17b4322864112120a9c4af835b06c60d5c4b341cb99b6255422e8d8302a622320e4c1c91016075447f41c98396072441a441386d20dbc45c42dd83ee0f9c20c80a7127625cc4ca88d712aa00c46ab85e50b3a191416e895f08260aec4ac4419814e258a15ec40b08120af21f3c0a712f506de4ad81b686bf0f9c20c8b6f06be000a20fcc0102a62d2220cc3e706c20db465744158006153c5b9432f83ba0cbc0f1400b801613da1abc00b06ad100e0058d6085c3002c17042c980160b2205ec00b017904860058120815f002c05743f38016168a032c00b00c90fa600590148773002c210409580160252049c00b01250c4e005841481eb002c07a42ed80160fa214cc00b1fe10a5e005849e8217002c085429580163ec2149c00b202d0a3e005869684db002c201425d80163f92031c00b00c5096600585848003002c00040cf8016033a119c00b144908be0058a1e845b002c36b422980161992113c00b1b85084e00585008403002c31b41f1801617320f6c00b0a1507960058d448367002c37741a3801616420bbc00b02ed067e0058cde832f0d540cac00b1c5214220c7cb3f16d22dcc52f80b90925059600582c903e105166db8dfe825311d40d1411f85da1552083c4470039040e00581028183113439040a7814e030410987988183029c1a480c1020e1e9c73b87a30d1a102429586330c56056c34d861f1c09041e0cf818f06920654083861f0c560a6413a86890365041e0cf8349031e065432e858711ee0794147822d050a09b2060c0c1014e067c0c78349053218cc31586930baa187c703829303ca23dc0ca87a10dce0eb43d240c1831e0d2413a841f0f3d029e1a480a703da063c0cf8279053218bc30c85c9040204a414580c10cba061c0cc82591f0e08b412981170289030602884d10942076a053c349031e067c1008dff11ee029c2ff84ad1511029e13c819f053218bc30c834911ee061c12c822d031e065c6ff84cb099e160c06081290a4e080405380a5051617fc7e88165023e041a0f0c28b03c1080613c819f06920a64315861f04020b4c47b420184f2067c09482990c5e186431686b70c6617543158187123609742b9800b04aa0d24028818f03fa10c470387e50fba) (ReplayFast.packedGroup 6 0x25f202bc057061d08be0d18561052d088e11f80b4843f0bb414c822f0ca60e8434c421d83ce32b20fbcb0315e22cf40e58b2e83cf2dd465d81cb17b1077e5fb8b9303973e6c2f2866907d63dfa0e4c9e70679070e1f8872c837b314c628836716b90616053817082f710940bd416b87de06a20adc73317b102160ed81e300b61272000c0010109037600080dc829b000434e410d8002056a082c0010b55040600085bc81d7000434f40db80021a6a06ac0d520062f2a06ac031005a2d9a067c1db1076078a059c7370dd23cda031c3751041002e0058063019d00e64858264803f054c5b740059a0a33f47798b908003001400080d5003e00e475289b88073001400f89f5021a1dd4473401f803e28640868105138a23bc05989a700d60c6c17180d50072284c25f8143115900e60b588ad056228b47748100803f277c06d80b3021a01ac06a840b06aa00e40758a31135e288c0e4814306ba22fc1c6801f14120be443981df0ecd007e08689af028622fc06a81e7003d03ae01c835513be036c059810d00d6000420581cd030a053450280eb146a07dc0f1896d0d02088c493414d829a0d742ed414d829a26aa0c2c2f910e6077c3a9414d8386259a01cc35513be036c086800101aa102c203840911fe23cc47c816b06ba21f401c838d0f761efc3e082c705f23f82088c3750919036e059810d00d60354204810513aa23844cf81cd01b627241ba839f091a39e46e681df122e09ac4c082570e91036e082810d0166267c0a180d5020a226c1c689d5021a238419b85e50cd204040de40b3821a0354059855b020a27144ea88e106aa093c4e7889b030a272410e8f510ce502ce08680d501b623bc50c855b039a0444456816b142614141ba838f06d62854059890d140203ac50d4111849e035206dc0d50ab60d5412780db146222fc0a681111445053647f83610b4a18fc0a640db81aa093c1aa855b021a06140e5816b11720d7406d41cb916623cc50e836b0de6259a0c2c11101a9043606a824d021904461ba839f077504360028001021a206c4d38ed7134504360c2800501aa04344118829101607241aa882f145a17b43208abd029a0d6c1b5882b100a14146e0410d800200cc0e58185000a035410f89e511de017412188ad1eca1794334836114260dd41cf848d0a620434088822900e9090e00080d5071a0f4210fc00103ab03a41a741cb800a00044fa8a191dae20d20c2c005000203540c28eb9138a3b5c4dc418580020354752881e82d70d947b086bc81d7114432782d481b7035435e86390cd204041218892800b036c002840e81b7041421a80eb0896036c15d40eb81d6167431c887b11fd03ae15e837d043e23fa06dc59d0c7221ec6cd89471016232c43e40058002001401d900b01a9001600280db01d6226a06dc0db000a2714000840b1ebe19ac323816b13aa03a4430881e82d70b0c48b8001081627544308919103d036e00289c500020d6c075816b01fe036c0e5881f0c9a192401085ef0b4a2f94216818511c1072e4e280010812036c0ea881e81d700144e280010396040433586470586245c12480eb103d092620481d59d7e27520e5c0d5049226020dec0d502d609241c9898082d7000406a85dd11350016002835d06ca06f4080866b0c8e05aa0dec1bd057a19342f781d503960cdc43e41cb8002072c06a42b185ba03520eac00101aa22fc0e5c1cb070e0b720e5c0d50492262a0dec2b1037a17942ce82bb039506f61588001037a075216ec249130d0ac60008829100a0e1c41741cb8002072c0eac0db1159072e06a801f84922642002c0050c7216743348f5f02d500162038409003e0cec19c8005085a0a920dec0d5003a09240d78a2d11b5007e3358647003e05ae15d82c302d6000445f8a19125a03ae074883a803f19ac32382bd01d620d407586730bde23fc00e8459035e2272000c4191ed610740e58001037a054c20c82dd05d20ac406a8515114221cc17f8883100a007c45f41bd85d2075445f81530395000600082e9056222e40de82ff13de03ac51842ff88323dac21182dd01aa0be402e82ff0a6237cc4ab8213075a14920dec82f11f20d5c17488b900020b7420c85e50b3a19a415e8f5f13de06f450e4357866e28c2000c2b106ae0dac1b28a1d000227bc51882bb0c9a17bc0e588f9073225b21abc2e9056222e41ae88b3000222840ea88be80030b74000841883ab0ac422581cb0056075415142dd85ba0ba40e58357140a054c453435785ba0d8c15881cb06ae112c1748a3102a622fa1b1c1cb1212191431c82e905620d8c45f844b1b710d8e16e82b106d628c4158844b128d0b7616e8f6a86c30d947af42e984a2035216ec41d08310ac606a8911086908761b08f5e82d70aec15e8834820313fc0808be4820b244406a40eb83aa225206ac40b080e0f9c06a80eb020a05ac420821d1ba2211c4388803066e17942ce866910c2217415682ab001e10dc1678f7f073e219a10ec0d5020a03ac21580d5020a05ac42083e7080e0de20e5c0a710a10416075839101d6072c1f389251c5a0dcc082821d1452159c50e421d87ce199c33985ef043a0ba47ab8a30843b072c482833714790416075892502d6072c1f3810508be2312082c0eb1c5a087406d8104843b03ac1f38407079229220b5c65701d703540e583e70702)))) (q (q (ReplayFast.packedGroup 6 0x414080847703161a2c3438f9d075a105c1e287ca803f007c02582c6803f012c32b80a7003d003632b804b000a00340338b2f02a62e92033c00907160014488800d00ce0a44025818b0c6a029c10e406780120e2c006804b000a244403380eb00da2ce452b81cd03ed01b6002800d00120e2c053815316e9019e004839707160d6c0068005122200dc02e801d00da019c075cb0302a62d3a036c18d1679019e0d781cb09f22ebc57880670bca19a419e833901f60f0c00d81df013607ea033c39916e90036025800512222cd46058d251a36002427c835b07162eac69080ff001a0e5c19e86730bde0cdc7cd80a315ad003607f8c0b0052062c1488c3315162b5c0238f9b0bca19a4006859b1efe317404183c11132340a025c39f06e60b02003c005122234946058dd1077e0ae4148835b1756346c1cb87ec800b0014759801d1ba23eac14883a700ce03b42558007077e3c5421c843700ba0b341d683af009607ec0b28e630dc60bdc3cf81d480cf00141df8f151ba23eac02e8eb3000e0a4421c8437059a0e9c1d683af0096029c588404b803a017401b8ed7045233540a7830b1a7e0d341ea40059222001c0028e2d001235b417582ab086e0ab400782cf073e012c0338bf91d86159c6004067800e001471680091ada0bac1558437055a003c167839f074a004479a8067164e10c467b830300da03d4200406d964e03c468440679222001471680091ada0bac1558437055a003c167839f1e6a17d4761806708622e3c0a98cfc80cf019c1fd404b980e347c6868b3115a60cdc2fa85e505e633fa002c911009600140538bda800b159c1c1804b17aa001c5fd80c306022a0460480051be210dc4d2891101a6057408981f301a20b845e0868103762ee2025c0051be210dc4d2838307160dcc1ad80071222012c061830101a6057408981f301a20b84340806d01d6159c68c8acd1952316c0dd8c2e81d7029c657406d800a37c421b8911000e0d6c1b9838b0706269402580c30602034c0f9815d02260b8434081b105d617d4222806d01d6000c44e85e50bee17c43228a2f1a0e327c62b865f185503ae2b3806d9222001c1ad837307160e0c0028df1086e269402580c30602034c0f9815d02260b8434080d1088a01b405d8ba914d62dc45af81bb16a9034e4d28086817700b407f84f902ba044c19086851d6a17942a48669039101b62fa800315b23414691848f028601b4135408784ba05ec0bb406d81fe0cdc2f2806d09fe088a03fc043010e3b92036c6690bc20cf42358397031630d2025c04b1a1a159c684404b828e37c421c8445013e0ad4025806d0006345456581cd0286334c0c085e50cd208fc386847b1aa633ec1e08d8880db0ad404f8df1088a159c025c1471a1e2b1c6898b99039a060427c80ff0bca17ac33486b5067a0afc74e85d302b100161c1838b06e60d6c0038911056a34a4036800501d6343c5fd8ac71a262ca45cc833709f203fc2f283090cd205042a5833d073a0e5c33f8679031604040a68c2d01a601fc02585a9040a02ea075c0a70ace329a002c06d07160e0c1b9835b122217d406182eb000a03ac2b3818d82a6000a075c0a70ace2c6a002cd2909560ad40028b0114a62ccc5768b3715fe2c9419b80ff09f2123c2f285ef0bbe19a40a0846508ce0cf41ce867d01d5001625580050fa230245a58a81181a2fcc07f84f9091e020c30786550b4a0cf41cb818b0de22ee2002c00515b23414691860f1abe0cda002cdf509f20ad42f286450cd2183c0028b911aa60cfc70486771d3901b61c1838b06e6001c488806d16562e8468e8d0918021a142fa80c30bca33f417582f280db24441b9838b000e019c03680f10bea054c5c740f182a62e5a036c91106e60e2c1c1818d00ce01b420f40c385b60992036c0a700da073455240678ace2cc2003c0c3000e06fc69740078186019c00383830716029c02880f11962372c7ba40f1814e37f426c83f10fc5030e033800706220eb416d8221018603c4148ceb3086e3b2a110c007075a062c7d581dd000e0e0c7d583ad09560ba41d982db00ce244418882fd04420a444a282e285230c440aa850f1961019e003803b1be210dc03383ad05b63b2c14885470ef9019e1888007095613bc16e8df1086e10e401d838307160dcc488811f1a5e019c17082ed1d960b5424783af09a20d345ea8cb116e200b419340679a5e0c4400e87511c962a2c1da8067139634d44f58d99026a397a176cd2f023e2694170805d1d960b541148cd5075e13441a68c9a85d308f416d42dd9222029c16e82e38ace32e216ac9a506220b5216ec4d90956185c3db42d580ba3b2c46683ad1a5e08a466a8d3e858f029c589418d965a2e8c0a98d18800f244471682ab055a00246e88437088a003c167839f031a0b1c003418d95fa29fc60180d709b220943db4007800e0b540c68a5085ab136419b85e70b42120c21788c6800f2cb40038ace858f0b1c0e681c70d850b1e0538caa8587244468b8d1105860dcc1c58d0b03962e72161c2ab055a002421b800f122a342a15ecad114de2b7c0e58ad68577029c30d872a8563184c2be429997b63adc64742979e2a07560ea80a70e0909ae0538c7e83731b040dc415182a2017a003c0d708a6228c75585ed000e0c3212bc36f191506960d281b084932a241a64243814e) (q (ReplayFast.packedGroup 6 0x9340308b6d00b20e4c642406180862a8c126814318e90156652833717a1010e0518043103a010c642805500c22db41ad836f194e156c1dd805501462f440308b6d005a32940218c85030617942ce836519420bdc60f8397073e36046484043806e28cc051806116da2f4475c8ca71f3617ac35a85e50cd232942268ca10086058c1c18ca280ab015475c8ca717a2115c0308b6d18ea00dc6528f650a9e17ac35a82bf14663282030c3bf0fd2007202cc1d10c8501560e88a3880a7153c5be404b830e3bf2023cd3101c2042a01dcbc918de2d4c1c7401186e60e0c053803b00a2011c08f83ad1c76165c0ae80110f5a1ecc38f87b101620162008c5f907be00442c182af08ba13aa023c03b07060dcc001801f0076000c4d884c5045613ba01dc047007634ba023c03b0006047c7b480a70712011c24382751f29011e2c38015000637142a8403b802a0eb41d9803b13d21ec40958e2300d603ca01dc003024a39bc1d983ad014e1edc4f487b90f621de4295829d0972036c315401f89de22bc1ed83df02d21bb47de40158006027c01d900b000e0efc7808dd11e2a37c41b98439002a007c028801d01d23b4403881af1fc2011c08f8f1f0af60014025820f0691012e16884dd1961011e01c80471a1233ac67c8d1117f6344c5cc84f908d21d0a023c0a7008732846538bd103962db201cc0a71949007e003803b1db500563068d89003a03a400a8071029d00360f18750800f001c004c1e30415001e003801f02f2002c004803b124a38b436a800d01ed007e492803b2016001c01c8df104ca10dc00f800701c6059c001803b1be200240a780690872402c05e800d0aae1574143809900bd007e05e827504ba24dc00f4039801200ec8058007017a09d4001829f1c9600541b9875b07da25a414190210b9500561ef83dd0b0602447b48e7c801300ec8058007017a09d40018015001237c4006826508720a1c0a8801f83621d6a004c007000600ec80580bd002a04b43c58e6b00a203443f88009151d005601d900b000e02f4005800d1b6a0a340bc8239007624946f88f1f086e15e41a18234801b001c01d900b0cae3d1c0324009814e25a2003c007124a00240018f7b001a3aa41449012801b38b40458091011e023400a81dd0076402c1b9838b07ba37c421b81ad03fa37dc1988d2f1cd611ba004c03b13ba0022005c3b31c590026003803b013e000c7ae86d101521df40fc808d011638b41b983ad1fc200240438ea9027d00262778081014e001415d8ca2800f38b400383ad1be210dc1b98995124a00ec04f81f31eba02a43be808d01163f840048751036224dc0d4808704360aec4cd40099e663a7c277823d04ee10940058224800f265401d80030152001c48984ef0af600e2003c3311a5e266c3a8400587d61eca001c00d000637c421b89a5132a249401d800500ba3eac07388cd0402053c7358006800b00240068003132a0014488801f00863a3c0e38ada808724440028003132a0034004801f09de24941618d2f05c21d4200fc4ef181e2a145ff8bd91a5e247c0e982e10eb1002600480031be210dc4d28445132a195c00289110bea3b5c061830101a6057408981f305c21a0400f84f90086303c5a78a8517ee2f145de80ff0042014a021c911000a000c4ca865700963b5c6f88437134a2494716835b0012030c18080d303e6057408982e10d02007c31a82bd0176008c5d78b7516c201b45ab401f8c6a2b7c6098d271976318461d802300d9003616d80031be210dc71683ad059e0054148803b05e100260258005000626540538cac8007012c002800307063c540048d6d1c1a00345688b2f083a30c423e8d0a801b000c1c184008007012c488800d08ba383478082af001e000c0c981f5003e010c50b82cf075a0ebc2cc404380c201542748047008501560d789cb1515011e02880a7162a0cbc1d540438692328a00fc00d08ba0abc00789110cae007c02384c51e82014402182cf077a11cc1a08d36808f030c3f984f28087007c02882c5098a387c27981ed002e094a001c00d08ba0abc0078f01000a000c00f804303160b2c0d881dd1e821fe2021c00d08ba0abc0078003003e383448883ad008610fc16280c31ef1010e1668e1f098a07b41348e6a803f285c25982cf074a08ca001c00d08ba0abc00780031e0238340258911003e3df450b8f9d059e0eb4735401f88ba0abc02884e90b2e070c26980a715ea11f436140039222195c0218003003e003422e82af1e0234a4706806703ea34cc07f807f00aa011c0c185e5014e31341a88c24808f30e465c8c5f008e12f203fcd3314b22cec58d8b09160a01b602381ff0181019e1ad818b1b420e5c03381e303ea37243de8fa704aa0ac405a4043803e003422e8043039606bc0d8806783ea0842021c6570086029c5714043803e003422e82af1e02195c4888055008617d40334043801a007c22b80431222117415780550cae3c04694806701860bac0538b6b01060f0c16b8f0f0cb1019e05380f308fa2db2021c00d1e02195c0dc84e6803f012c00f8b2b0cae2e844888c01001a3c0422e82af0326346419b85ed0b6207340338d0901ae050c7a981410086041474040678096007c595865717422444600800d1c1a3c0422e82af032634640e68d29062217d467e8083028204640da807f185e) (ReplayFast.packedGroup 6 0x3ae40d789e90309013600781e2803f003c0fd401792661eba007c04d0142003c780834a801f003c050804d00a2005c457828503ba007c2cb83290939003e02681ab0142003c157834a803f0284026801f00060d2a00fc0b7009a014400b80a1132a0a2c0d7889106b60f5c0758e6b14c2007a075c2f50e02047c7378348816f0134028801701420d2c70683d706e6017400f8e6b016d038e0cc8e62816f05543f840a1809a010400b8051009b00e402640678dc20452020c75104e6007403380a109e6165c3a88041133639bc08f40a1898e01043a84067844a13bc25889cb1a6a08440c58907065207ac2c4813d10da08dc6ba80b70a3a1e22020c1b1008216342c9828c808300744cd81b1139613bc0288287008215ec2cb8067173608aa020c1b1003a266c4e584ef096222bc028816b001e0104157832d0692391c12581f9096a04e438f8119014205b206ec09b094e0c8a06dc91d1551036629b8512806703840738e1d03ca00ca06bcf0105c1034e14983a31091031665c825716e5030e0d781a480632b6c0e981c715090096012803114e90306125824d072902ee0e08122808f011c00e407f834e01fa05bc43b04d102d6189819e815f020c00e86cf015d015625784b10b7d003628d851f1169001e02a800d000e01f60068011814e00f40088dd0801b195c006805580b20022006c27f001a09fc0688039014e244438e8015006e374478a8297003a0394076837300e23af402a8729082a054c183405584a6042c00d807d016a2c4c58d805515c502d67c98cad03ce32ca056c7b50133029c70140399e02117415582af122202640538373002a1b0c028863d00723c0404c805109c9026601c891108ba0aac4a582b3002a3c0418880a7013207d417080b50766099405681cf1f5902d60538945018a32c2056c2751862372480f40998072117400a80a7055e0aac1b98f0112221b0c00783310656108c31e81e303ba07d46e48f2d1bc612641f94007800e03ca01cc0a7007a117400882aa8067007401c8033014a111a01cc0e700e203840858e1c806702940f9801d007609d401980710036076c04c8305007234ec137801503f215e425482751ac6039c070819101d211843fd815e807303a400e803b04ea02640ed83051da202b40198071035e06b421b8463055e07e44db817f0bce16843cf8549090a00e2056c01d007609d40ed80e701d2038404c830b1b4207cc6a185870af60a5413a825303c226a204cc03301221834070807101d2039c02381db088e07cc18280991d0a350a04cc099087a11047dc8843021d026600d82e519aa3da409a8d6e8077007404c80910c1a038403880e70076011c05a824b015902d60f28e1c808f039c02340ad8132183400e803b03ae03a419a81af03e6029c01e80b9015a02d45ad8c4b182a30f4622802d113a04c444b85e5016e02ec62140b5816a308c26c8491118d02d605c846b0186227406085e518ce31ac2d68131016a3a9463140c396ea04c400a8b66818311ac048889d0bca19a40608cad09fe178424582e707823c8c1ad83651ba23232060c89d0bca11ac2488131002a3b9c64340ad817232dc6248c2118d232ac5b98ea7092213fc2f2846d0cd23254056835b1ba23ce205dc669015902de1ad8dd1049a06f2056cebb1e460e5c1e090111d9500ee073807101c20244019801b088e079405381af002a00ea04cca21002a03a4056855901ce00740708099035e00cc0538c8b073e0e3c1ad84031e7102b604c80e91da200e601c80a70fea1eb204cca21002a00740d78099014e3394028801d035e0d1c054c7331919026607480511e26015a047c24b006a0022046c5951f75022617d822e810f0a643bd808717b23adc6464087810e3adc3428c8302e62c32043caf5179e2f2c5f68db28107033c00e408181ca03b4150810b1e120f2c133828e80ff052457c8027168101b623484d680d3029c54d4067862234bc4d88f4e80c306cc2088d3101dd0176188801080b301e44eb805b03b5015e053803c80ab02dc7cd404380ba015a01ec055007a2db402c8043194e0dbc0018c848087010c030899b0222004c8058a3880b300f402a8b6d194a2f44226804313362a8c6488049004201841998337091217942f3811b028216742d0859b01b202b404180dc807b329402a835b00c2010c5518bd11336008c1258c7500b2321401e8089192201b42a78abe80ab01545b68f03007a32945e8806718ea01a4036d00b194d01a6226806100862a8c0f4854f0bd6179c35a85a11d620d4c63283771921019e02a824b16d901560218aa3028201841998ca517a2015464880fd066e12242b885e50b3a3afc4308e930162040433f405580ce3194030839f194a010c551814318ea2f4402a844d0d6a23d41b983bb0a92156c7588ca680cf01841cf80431b9a0dcc47a40558bd6010c02a8aa280c3010c0308067194e0e241ad88f480cf0184021806717a201b41c5806916d901b610a806080cf17b4320806106b6010c5518bd10046115c03382a71909019e2f28669194213e4030835b07160e0c5b6880d194501866508061194e13e40338b6d06ce01b42f286691aa60f041f583ff194501b60338b6d17a20184653804300d3266c7cd406780862a8c5e88ca5066e32940308ca71942010c55185ed0c82195c15b8c8480c3))) (q (q (ReplayFast.packedGroup 6 0x131411589b0807f0104262802300de0c3c0b78057063e13a400784b1095e09ec01f808f1182042440b8879071a3efa01fc04100ae014400784c5004601bc18780cb007e04cc4ad84e902de01dc0d6843f063e12bc258827b034601144f1879b1ff901160208057007200fc00781af063e01542908217008a090a01fc041098a07e401c800f004601bc1878161018e05a44ad801d03b20fa402f803f025101be024800f03c6003c0208057096200e402481af09360c7c27484c500a2135405788e905ce0edc13d807f0346022445d83d308c6029c059864b092e120c35586ad0c8217bc1528183179501360d780a718de31ec63884330d4a1ab42ce85ef1a7a060c5e44049803a003c10540418082003c0044041814e01ac41287ad0162037c2e08631053500a6516817d0a0e00a45914023801e008c6d0800307b1008e020801d0092062c25884af040e008a024c041003a003c0ed4041809a003c02089cb00720762020c4c5001e032473182c51a6a010427484b10461008e00781db03ea1ef200cc09504ea024c0538c8b190211a402b85490c962f2c13f84850d4a1aac2ce85b100322a740f1804910c2008c3b1831700dd00660538549012a322c640846901022d9c13a82a100b6399404a82750542016c0538c8b0a92192c640846904fe121435685ef01022d9c5e580570032228c5864019820e039c07080190242106c04d4095814e322c640846900ae1524637800f200a323426c847f0d4a16745e5809501a220cc54e801d05ee025c0d78c1b16ce22a41bf8b0d19060244083409b8766047a04ac0a71916003c8028c8108d2152402b8c8d09b211fc35685ef179602545b38097066e2a7204bcbcb001e323426c801d035e0c5204ac0a71916003c8028c8108d2152402b8c8d09b211fc352859d012a007452281af183622a41bf8b0d1c32320a04ac0571916003c64684d919020c7454e40938b2613cc277800f0981020608b80d51dda2f2a03dcdd103c501de00784af09623ffc0f7827080a70dbc029402b80560fe2038c0a700e201ce01987b480e3029c14d8071015618cc03987b102560432039c00b014e0a6c038816902f218b435b83b10f720eb43d78077084e15dc1f0807280ef0f9461b40738f66145c739407180162672032c00b00ad00ce1f88dca802f002c1758175023e1aec3bc400b8016004e18880ac801b00c4747400b80160c8418880510ef21eb43db800d0ea2004c12089450c660ec43d8812b1dd50036006803280270d2402887510ef21edc25c8e94801b00342ca800b0642014420e83b10766156c00b8657055a004c0cb80a706be1eba00bc00d0ab60ecc12580a7002d0036125824d00c9002e0058179001a2e1a032c00d001e0192005c0a700a21edc19087ad00f601c4005831100a212dc74a83b31289002e0068073001638b408187af001e09d403b407b80e21d4203bc933023a14540c74073864201c46d082248017029c0398077001615240388321001a03441e68a9b18de01ec05d8da1183101ee006807100e60f34637841d076631e427a87af02560dac03d407780e2029c1e68c7a80e701c405380511c02169a038c033001a093405e4061814e02ca019c00d03c5006e0388032801b029c072801b001a018400e828b090e350c7da807100e603a407681fb03b6035c6ee85950a92014450b85fd04ca06b40c884cd00ee39e44918cd9063203ac04a407780ee0b7c1f1407787fa39ac65a8bd5191236f46544061803a06bc0538061001a03a400d81fb01ae0bdc049800d003a01cc07280ed00a20d6c20189330b3214ea030c01b01d2007c150401b801a006c00e807101da0394040807700c2025c32b841d014e0aa43d7826d076606bc142809393d205c2040c0ed01ca0074039801b0642034c6a48423083a0034038805103ca34c416483a31c6202041ac8da3032902060fa8fd50b02160c252850d016a0dcc2308443033a0ee203bc01b083a007403880730642352400680e501da3f8404983ad00ee042c7848081051e09841494077801a006c00e807300ee024e15680be80ef006c00e83ad00ee09d41428e7700d6388a03bc00d04a5006e006801d00e201cc07280ed00ee0b6404d8899094e335400d81f103ca04dc1de809313ba0f3c06c801d01ca07d40068461116a3c2a049c0e5003a01cc038801b01da07c409b81e5038a0f7c2bb80a080ef0994006801d00e201cc07280ed016e024c0b3814f012e06dc1fe8061000601dc1ca87ae812701440498cd904ca007412d801d00e20994028809319b2256c0718073016e160c1f182eb03ea0034074834d1cd6324c6598c9b196a32c458a8ca908d222dc247860f09f23902071c051012633642c18b4681270a4c132801d01da26941d3843d08ee038c0498627054102de006801d00e201cc07280ed00a207946988097059202dc1d1828f077a189c2438fb519b23f5407740bf817e1eba077c745075228da075c25304ce2bba069ca4b04b102de1b880d28143003407285810b06086417b83f6801b093400680a11d72091c00e81af0776358c05381a0813b02cc3d7400d803a01c403980e9001a147c28d81f5028a014450b8ecf048e02740ed400d81d207ec053801d00e603a407280ed0a42034400684031e161ebc08e8ae316e62dac5438b3e81430074126852106b6) (ReplayFast.packedGroup 6 0x45eb401780022f2a009c001167d00460008bc8801b00045ed400b979a00060058001001e0032005c013014e0044126800a802300043a8400b8006002c00a8017039a00a2000c0110002185400f401780162ab40168015800a0092009c00d0023002c0f1400d8416002e004801101461d440eb800f001a004c0058eb3002e10e401b83228027003400880a30ea2075c00780171d6610e400a83230061003600880a30ea2075c007800d0026002c20e82eb1cc6008c00081fb1e16029c79e8086801b075c03580a7007a00341758e630002003c13a81fb049a3c2c0a58086802301f401780a30022009c0198035003100ce019825280330ec43a88047014e0062019c4870b2a02341164011814601ac39989e900210026125803304960022018c0a7001a00f200ec4df003900be0538072804b003c0178003007a006c26c8c8b17ae009476c8da6805f003c001803d0036005426c80db09e22c5a016c567154d006e00d87b68043006c4a2400b8036002a00ec4d90005003600d803e800b006c022400397b200145558003003a06bc1df80a8800b000c035800d0cae0012001ccb7000632345ec802d00621cca001c02d17b2003405c8cb716ea2aac0108183005e17942f685e7007a16742d885a11c8a000c64b402f80362dd40228038805b00740d78b75196e2f640168f05005e2dd478a8039802a32cc0a98b18805f32345ba802f196e4014151401b80720c4401d40118022029c637401180d200440348657052d0006000803703ba061c00d828b0e99006e1428000800b056c6464001814e1d440218001049a2f6a000c24b00862cfc00e8a75001e2f640f9801b008200145e58001009501065eb81b1001e2f640458091018601245e782630c22089c3588887008200f2025c23f178d010e00a8042809306c4061825504be019a021c24b003a09340218dbf039a0312021c01d098607343cb4005800a3dea020c00502f500fe0028124804f00141cd401b800a1df200bc00511d1002e1958005800a01443db40058086029c020827500ca001426c8017053a1ee471a862f0f5e1b341d685530f610016021801b0a8e010c00280a7008209d43d684b70016138200bc04104ea005a005c04104ea002c00bc3b31bda1eba005c1790036002c02887b9128a38d471287af01ee0fd436a4005807e029c02082750f5a0a74319862b1b2218a42ea87b3014e010413a80650036034400283c70c36282c0ab82ef013e009c07f810d002e049c2da403f807e010e3da804104ea0fc41224041841a006c0f1403f8036151a019c01b010500ae00d834e8047093401980370056008c75c8035003601e401f82a1019e11c4124841d0656012c2648041136900ce0158023083a108c75c8311003601e427680490656029c0218e6500960eb406080470065012600d8423004601244558e65042600ac20e8eb9006a01e40d7804d1cc6033437182f7116a299c03080f90309013600d84230046013a024c03700463c2c0fd403780362882015c023083a108c00d839b06ea1414015843d0872087c0978e828057006c03c802b049a076a015c01b07360dd421280630046108c03c82f700b600fc03a802b016a0cac06688008057160c3f789430109008e01a845b064a008c20e802b1eb23bd2015c00f0542006c011803511e2008c195818706220eb43e9802a806b006c1d8839b00c60ecc20e8049006e00d4025c0a7013900ce019801b00d60c3c4ad80ab0e3e1de425c83450096170a024c01b00f201d402d8f80808f062c0ed40458016359a019c0330f6d00ee04c87b5006600ec13a8057063e011405380650c7a3a443d6404580ca1c7a01dc0650e3e00fc0198751014e09f46ef4033804613bc188803313d224043da80a7053618ac30f802309de0c4474f8f3300a209dc01d809f05a607ea01dc71f1c2e1de2019c28b00462362015c02309561de43db84e30e3d00a665b8cb90ace32c200dc01b001e0074019801f03ae01c406e8d488037006c00e806500ba01ea00dc0a7003a06bc6a0801b027600740d7803300ca029c06886cb0056322c5e58b0d0a9e00a450182030bd2310421786b103ea2204646402b803a06bc0198065014e03444e6873305462f5c57a863b0a9e00ac2d08bbf085207d41bd4033814a011c00d8033020e094a019c015014e09d401d800f003a075c0d780a500ca012408380d4803701940538033003a3a940d7801b04ea003c0eb803b0092093c06a401b806600740528ea50476038407380a700362f245e58e1d020e079459f8bd306ca1ebc29089e88067093475c80a7009a01141508da11dba0a0413c80330f7206243d24045808a0072026c0a71d7200740d7824d1a8227a40058eb9003a06bc0538251003101265eb8bb517b22f2c26c89408033152406a80190e662f5c0368bcc807f014403c80510046016401f84ef062206bc02485d7014e05c470187da809300fc011892e808b029c0d78d4080831414059851d0f5d00fe02880790b2e00fc0118de11e66021201fc03f00a2008c2cb8de111d23a84276403f80a2010438d803e8083014403c819b03b500fe01181fa807313bc011c039007e0c4401184d5001e011408f82eb098a0104024804d1e622e6c3cf4045801e01247a0803f06220ca405381db030e1de43d682090535010601f83110046)) (q (ReplayFast.packedGroup 2 0x14000400b83c6004400c8013035e001c03e802b002e03543cf8053001a1fbc00383bb070a007a003c0070016156c106400b814e002c007866100060054000400b841a001e005828b000d002e00480a701aa005c00c81af0a92008c036800a80470a2c0538047076201ca000c0011bd5007e0008ebc8033) (ReplayFast.packedGroup 1 0x14e006400080070041000600480a7001609340058019001e006c00e803d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25414 : (runProg 6 (evenMask 217) (s25414,get4 s25414 0) p25414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h76 h82 h86 h88 h90 h94 h100 h102 h108 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4553 u36 36) u38 38) u100 100) u102 102)
  have u81 := (R (R (R (R Z4554 u36 36) u38 38) u100 100) u102 102)
  have u33 := (R (R (R (R Z4555 u36 36) u38 38) u100 100) u102 102)
  have u97 := (R (R (R (R Z4556 u36 36) u38 38) u100 100) u102 102)
  have u12 := (R (R (R (R (R Z5012 u36 36) u38 38) u76 76) u100 100) u102 102)
  have u14 := (R (R (R (R (R Z5148 u36 36) u38 38) u78 78) u100 100) u102 102)
  have u29 := (R (R (R (R (R Z5663 u36 36) u38 38) u93 93) u100 100) u102 102)
  have u32 := (R (R (R (R (R Z5708 u36 36) u38 38) u96 96) u100 100) u102 102)
  have u62 := (R (R (R (R (R Z5760 u36 36) u38 38) u100 100) u102 102) u126 126)
  have u13 := (R u29 (R u15 (R u14 Z621 14) 15) 29)
  have u16 := (R u15 (R u14 (R u12 Z759 12) 14) 15)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u61 := (R u63 (R u62 (R u29 Z3128 29) 62) 63)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have good : Claims4 f s25414 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5954,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1136,Z6603,Z1136,Z1136⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R Z7279 u82 82),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,Z3539⟩,⟨⟨(R u1 Z200 1),Z6106,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 (R u12 Z1413 12) 32),(R Z6760 u82 82),(R u32 (R u12 Z1413 12) 32),(R u32 (R u12 Z1413 12) 32)⟩,⟨Z2669,(R Z7522 u88 88),Z2669,Z2669⟩,Z3735⟩,⟨⟨(R u1 Z426 1),(R (R Z6224 u82 82) u116 116),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z2010,(R (R Z6914 u82 82) u116 116),Z2010,Z2010⟩,⟨(R u113 Z2940 113),(R Z7812 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4800⟩,⟨⟨(R (R Z887 u17 17) u22 22),Z6411,(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨Z2171,(R Z7134 u116 116),Z2171,Z2171⟩,(R u127 Z3253 127),(R (R Z5474 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5994,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z1191 32),(R Z6662 u116 116),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u108 Z2493 108),(R (R Z7317 u88 88) u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3591⟩,⟨⟨(R u14 Z249 14),Z6135,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R Z6798 u88 88),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2739 113),(R Z7546 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3773⟩,⟨⟨(R u90 Z505 90),Z6270,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z2065,Z6997,Z2065,Z2065⟩,⟨(R u90 Z3007 90),(R Z7849 u116 116),(R u90 Z3007 90),(R u90 Z3007 90)⟩,(R (R Z4861 u36 36) u100 100)⟩,⟨⟨Z961,Z6458,Z961,Z961⟩,⟨(R u108 Z2218 108),Z7159,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3320,(R (R Z5618 u38 38) u102 102)⟩⟩,⟨⟨⟨Z88,Z6031,Z88,Z88⟩,⟨(R u90 Z1317 90),(R Z6706 u116 116),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2534 113),(R Z7401 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3639⟩,⟨⟨(R u79 Z334 79),(R Z6160 u116 116),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6859,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u127 Z2834 127),Z7604,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3843⟩,⟨⟨(R u12 Z567 12),Z6310,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z2109 u33 33),(R Z7043 u82 82),(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R u127 Z3057 127),(R (R Z5212 u36 36) u100 100)⟩,⟨⟨Z980,Z6540,Z980,Z980⟩,⟨Z2295,(R Z7198 u82 82),Z2295,Z2295⟩,Z3395,(R (R Z5769 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6070,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1370,Z6735,Z1370,Z1370⟩,⟨(R (R Z2593 u82 82) u116 116),Z7488,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3689⟩,⟨⟨Z380,(R Z6195 u82 82),Z380,Z380⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6884 u82 82),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R Z2881 u64 64),(R Z7763 u116 116),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3878⟩,⟨⟨(R u79 Z744 79),(R Z6374 u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2143,Z7080,Z2143,Z2143⟩,(R u127 Z3162 127),(R (R Z5281 u38 38) u102 102)⟩,⟨⟨(R (R Z1021 u88 88) u116 116),Z6568,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2345,(R Z7231 u82 82),Z2345,Z2345⟩,Z3465,(R (R Z5808 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5962 u82 82),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1154 u31 31),(R Z6619 u116 116),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7287 u82 82) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3547⟩,⟨⟨(R u1 Z213 1),Z6112,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1429,Z6767,Z1429,Z1429⟩,⟨(R Z2673 u36 36),(R Z7527 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3756⟩,⟨⟨(R u65 Z441 65),(R Z6231 u82 82),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z2025,Z6945,Z2025,Z2025⟩,⟨(R u113 Z2952 113),Z7819,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4807⟩,⟨⟨Z922,Z6426,Z922,Z922⟩,⟨(R u108 Z2176 108),Z7143,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u127 Z3258 127),Z5481⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6003,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1202 32),Z6667,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u49 Z2509 49),(R Z7340 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3613⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z6140,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1758,(R (R Z6803 u88 88) u116 116),Z1758,Z1758⟩,⟨Z2750,(R Z7553 u88 88),Z2750,Z2750⟩,Z3795⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z6280,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R Z2078 u100 100) u102 102),Z7018,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u63 Z3023 63),(R (R Z4868 u38 38) u102 102)⟩,⟨⟨(R Z966 u81 81),Z6470,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2230,(R Z7167 u116 116),Z2230,Z2230⟩,Z3326,Z5636⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6038,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1324 90),Z6711,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2543 49),(R (R Z7408 u88 88) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3647⟩,⟨⟨(R u79 Z343 79),Z6166,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6866 u116 116),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u127 Z2846 127),Z7628,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3854⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z6338 u116 116),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z2116,(R Z7047 u82 82),Z2116,Z2116⟩,Z3071,Z5241⟩,⟨⟨Z984,Z6547,Z984,Z984⟩,⟨Z2326,(R (R Z7203 u82 82) u88 88),Z2326,Z2326⟩,Z3434,(R (R Z5774 u36 36) u100 100)⟩⟩,⟨⟨⟨Z139,Z6086,Z139,Z139⟩,⟨Z1382,Z6741,Z1382,Z1382⟩,⟨(R u49 Z2597 49),(R (R Z7498 u88 88) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3697⟩,⟨⟨Z392,(R Z6200 u82 82),Z392,Z392⟩,⟨(R Z1923 u97 97),Z6893,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2899,Z7774,Z2899,Z2899⟩,Z3882⟩,⟨⟨(R u79 Z748 79),(R Z6380 u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2153,(R Z7086 u88 88),Z2153,Z2153⟩,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z5294⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z6578,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u62 Z2354 62),(R Z7253 u82 82),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3491,Z5819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5970,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1174,Z6628,Z1174,Z1174⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7291 u82 82) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3557⟩,⟨⟨(R u65 Z227 65),Z6118,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R (R u29 (R Z1470 u13 13) 29) u30 30) u31 31) u61 61),(R Z6779 u88 88),(R (R (R (R u29 (R Z1470 u13 13) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1470 u13 13) 29) u30 30) u31 31) u61 61)⟩,⟨(R u49 Z2707 49),(R Z7532 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3761⟩,⟨⟨(R u65 Z450 65),Z6246,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z2030,(R Z6952 u88 88),Z2030,Z2030⟩,⟨(R u113 Z2958 113),Z7828,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4828 u36 36) u100 100)⟩,⟨⟨(R Z940 u17 17),(R Z6439 u116 116),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2180,Z7148,Z2180,Z2180⟩,(R u127 Z3263 127),Z5491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6016,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1254 29),(R Z6691 u116 116),(R u29 Z1254 29),(R u29 Z1254 29)⟩,⟨(R u49 Z2515 49),(R Z7392 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3617⟩,⟨⟨(R u15 Z309 15),Z6146,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6822,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u86 Z2792 86),(R (R Z7561 u88 88) u116 116),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3813⟩,⟨⟨(R u15 Z530 15),Z6287,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z2082 u100 100) u102 102),Z7026,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u63 Z3035 63),(R (R Z4874 u38 38) u102 102)⟩,⟨⟨Z971,Z6486,Z971,Z971⟩,⟨(R u108 Z2274 108),(R Z7171 u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3357,(R (R (R (R Z5755 u36 36) u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6047 u88 88),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z6725,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u49 Z2547 49),Z7447,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3663⟩,⟨⟨Z353,(R Z6172 u82 82),Z353,Z353⟩,⟨(R Z1817 u97 97),Z6872,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z2852 127),(R Z7670 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3863⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z6354 u88 88),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R Z2130 u97 97),(R Z7052 u82 82),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R (R Z3094 u44 44) u64 64),(R (R (R (R Z5268 u36 36) u38 38) u100 100) u102 102)⟩,⟨⟨Z988,Z6556,Z988,Z988⟩,⟨Z2330,(R (R Z7208 u82 82) u88 88),Z2330,Z2330⟩,Z3452,(R (R Z5783 u36 36) u100 100)⟩⟩,⟨⟨⟨Z173,(R Z6091 u116 116),Z173,Z173⟩,⟨Z1392,Z6747,Z1392,Z1392⟩,⟨(R u113 Z2633 113),(R Z7503 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3704⟩,⟨⟨Z401,(R Z6210 u82 82),Z401,Z401⟩,⟨Z1989,Z6899,Z1989,Z1989⟩,⟨(R Z2909 u88 88),(R Z7794 u116 116),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3886⟩,⟨⟨(R u79 Z752 79),(R (R Z6390 u88 88) u116 116),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u108 Z2163 108),(R Z7091 u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R (R u62 (R Z3203 u30 30) 62) u64 64),(R (R Z5434 u38 38) u102 102)⟩,⟨⟨(R (R Z1075 u81 81) u93 93),Z6588,(R (R Z1075 u81 81) u93 93),(R (R Z1075 u81 81) u93 93)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z7263 u82 82),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3498,Z5848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5982,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1180 u88 88),(R Z6643 u116 116),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z7308 u88 88),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,Z3575⟩,⟨⟨(R u65 Z238 65),Z6130,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R Z6793 u88 88),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64)⟩,⟨(R u113 Z2731 113),(R Z7538 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3765⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z6256,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z2050,(R Z6957 u88 88),Z2050,Z2050⟩,⟨(R Z2989 u26 26),(R Z7837 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z4834⟩,⟨⟨Z950,Z6447,Z950,Z950⟩,⟨(R Z2210 u44 44),Z7154,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R (R Z3316 u96 96) u126 126),(R (R (R (R Z5608 u36 36) u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6023,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1271 90),Z6700,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2526 113),(R Z7396 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3632⟩,⟨⟨(R u15 Z320 15),Z6155,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1785,Z6844,Z1785,Z1785⟩,⟨(R u63 Z2815 63),(R (R Z7565 u88 88) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3826⟩,⟨⟨(R u79 Z555 79),(R Z6294 u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z2104 u33 33),(R Z7034 u116 116),(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R u127 Z3049 127),Z4886⟩,⟨⟨Z975,Z6535,Z975,Z975⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z7184 u82 82),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3378,(R (R (R (R Z5759 u36 36) u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6063,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1362 u31 31),Z6730,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u49 Z2551 49),Z7470,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3670⟩,⟨⟨Z369,(R Z6182 u82 82),Z369,Z369⟩,⟨(R (R Z1894 u33 33) u38 38),Z6880,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2871,(R Z7751 u116 116),Z2871,Z2871⟩,Z3873⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R Z6367 u88 88),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R Z2135 u97 97),Z7067,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u108 Z3109 108),(R (R Z5274 u36 36) u100 100)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z6562,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2341,(R (R Z7213 u82 82) u88 88),Z2341,Z2341⟩,Z3460,(R (R Z5797 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z6098,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u32 (R u12 Z1400 12) 32),(R Z6754 u82 82),(R u32 (R u12 Z1400 12) 32),(R u32 (R u12 Z1400 12) 32)⟩,⟨(R Z2645 u116 116),(R Z7508 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3719⟩,⟨⟨(R Z405 u88 88),(R Z6219 u82 82),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z2004,(R Z6907 u82 82),Z2004,Z2004⟩,⟨(R u49 Z2920 49),Z7799,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4777⟩,⟨⟨(R u79 Z793 79),(R Z6398 u88 88),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2167,Z7101,Z2167,Z2167⟩,(R u127 Z3249 127),(R (R (R (R Z5464 u36 36) u38 38) u100 100) u102 102)⟩,⟨⟨(R u94 (R u86 Z1122 86) 94),Z6595,(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z7272 u82 82),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,Z3519,(R Z5887 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5955,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1141,Z6608,Z1141,Z1141⟩,⟨Z2401,(R (R Z7280 u82 82) u116 116),Z2401,Z2401⟩,Z3540⟩,⟨⟨(R u1 Z201 1),Z6107,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u12 Z1414 12),(R (R Z6761 u82 82) u116 116),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R Z2670 u36 36),(R Z7523 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3737⟩,⟨⟨(R u65 Z434 65),(R Z6226 u82 82),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z2015,(R Z6915 u82 82),Z2015,Z2015⟩,⟨(R u113 Z2943 113),Z7813,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4803 u36 36) u100 100)⟩,⟨⟨(R (R Z888 u17 17) u26 26),Z6414,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R u108 Z2173 108),Z7136,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u127 Z3254 127),(R (R Z5475 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5995,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1192,(R Z6663 u116 116),Z1192,Z1192⟩,⟨(R u108 Z2497 108),(R Z7318 u88 88),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3593⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z6136,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z6799 u88 88),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2743 113),(R Z7548 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3774⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z6272,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z2066,(R Z6998 u116 116),Z2066,Z2066⟩,⟨(R u90 Z3011 90),(R Z7850 u116 116),(R u90 Z3011 90),(R u90 Z3011 90)⟩,(R (R Z4864 u36 36) u100 100)⟩,⟨⟨Z963,Z6459,Z963,Z963⟩,⟨(R u108 Z2219 108),(R Z7160 u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3323,(R (R Z5619 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6032,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1318 90),(R Z6707 u116 116),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7402 u88 88),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3641⟩,⟨⟨(R u79 Z335 79),Z6162,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1791 u33 33),(R Z6860 u116 116),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u127 Z2837 127),Z7611,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3847⟩,⟨⟨(R u12 Z579 12),Z6316,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z2110,(R Z7044 u82 82),Z2110,Z2110⟩,(R u127 Z3061 127),(R (R Z5213 u38 38) u102 102)⟩,⟨⟨Z981,Z6542,Z981,Z981⟩,⟨Z2300,(R (R Z7199 u82 82) u116 116),Z2300,Z2300⟩,Z3397,(R (R Z5770 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6075,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1375,Z6736,Z1375,Z1375⟩,⟨Z2594,(R Z7491 u88 88),Z2594,Z2594⟩,Z3691⟩,⟨⟨Z383,(R Z6196 u82 82),Z383,Z383⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6887 u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R Z2883 u64 64),Z7765,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3879⟩,⟨⟨(R u79 Z745 79),(R Z6375 u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2144,Z7081,Z2144,Z2144⟩,(R u127 Z3164 127),(R (R Z5282 u38 38) u102 102)⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z6572,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2347,(R Z7234 u82 82),Z2347,Z2347⟩,Z3467,(R (R Z5811 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5963 u82 82),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1155 u31 31),(R Z6620 u116 116),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7288 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3550⟩,⟨⟨(R u65 Z221 65),(R Z6114 u88 88),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1435 90),Z6775,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2700,(R (R Z7528 u88 88) u116 116),Z2700,Z2700⟩,Z3758⟩,⟨⟨(R u65 Z446 65),(R Z6238 u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z2027,(R Z6947 u88 88),Z2027,Z2027⟩,⟨(R u113 Z2953 113),Z7821,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4809⟩,⟨⟨Z936,Z6435,Z936,Z936⟩,⟨(R u108 Z2177 108),Z7144,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u127 Z3259 127),Z5482⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6007,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1205 u22 22),Z6670,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u49 Z2510 49),Z7376,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3614⟩,⟨⟨Z300,Z6142,Z300,Z300⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z6804 u88 88),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨Z2753,(R (R Z7554 u88 88) u116 116),Z2753,Z2753⟩,Z3799⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z6282 u116 116),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z2079 u100 100) u102 102),Z7023,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u63 Z3024 63),(R (R Z4871 u38 38) u102 102)⟩,⟨⟨(R Z967 u81 81),Z6471,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2241,Z7168,Z2241,Z2241⟩,Z3327,Z5647⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6040,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6713,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u49 Z2544 49),(R Z7409 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3649⟩,⟨⟨(R u79 Z344 79),Z6167,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6868,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u127 Z2847 127),Z7629,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3858⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z6342,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z2121,(R Z7049 u82 82),Z2121,Z2121⟩,Z3073,Z5243⟩,⟨⟨Z985,Z6548,Z985,Z985⟩,⟨Z2327,(R (R Z7205 u82 82) u88 88),Z2327,Z2327⟩,Z3437,(R (R Z5779 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,Z6087,Z141,Z141⟩,⟨Z1388,Z6744,Z1388,Z1388⟩,⟨(R u49 Z2598 49),(R Z7499 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3699⟩,⟨⟨Z394,(R Z6202 u82 82),Z394,Z394⟩,⟨Z1977,Z6894,Z1977,Z1977⟩,⟨(R Z2906 u116 116),Z7778,(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z3883⟩,⟨⟨(R u79 Z749 79),(R Z6386 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2154,(R Z7087 u88 88),Z2154,Z2154⟩,(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64),Z5295⟩,⟨⟨(R u86 Z1052 86),Z6580,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R Z7254 u82 82) u116 116),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3493,Z5824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5974 u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1176 u88 88),Z6631,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7292 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3560⟩,⟨⟨(R u65 Z232 65),Z6119,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R (R u29 (R Z1471 u13 13) 29) u30 30) u31 31) u61 61),Z6789,(R (R (R (R u29 (R Z1471 u13 13) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1471 u13 13) 29) u30 30) u31 31) u61 61)⟩,⟨(R u49 Z2712 49),(R Z7535 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3762⟩,⟨⟨(R u65 Z452 65),Z6248,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z2038,(R Z6953 u88 88),Z2038,Z2038⟩,⟨Z2961,Z7829,Z2961,Z2961⟩,(R (R Z4829 u38 38) u102 102)⟩,⟨⟨(R Z941 u17 17),(R Z6440 u116 116),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2182,Z7150,Z2182,Z2182⟩,(R u127 Z3295 127),Z5503⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6018 u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z6692 u116 116),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u49 Z2518 49),Z7393,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3618⟩,⟨⟨(R u15 Z315 15),Z6147,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6825,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z7562 u88 88),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,Z3817⟩,⟨⟨(R u15 Z531 15),Z6290,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2083,(R Z7031 u116 116),Z2083,Z2083⟩,(R u63 Z3036 63),Z4879⟩,⟨⟨Z972,Z6490,Z972,Z972⟩,⟨(R u108 Z2280 108),Z7172,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3359,(R (R (R (R Z5756 u36 36) u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6050,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z6727,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u49 Z2548 49),Z7452,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3665⟩,⟨⟨Z354,(R Z6174 u82 82),Z354,Z354⟩,⟨Z1885,Z6873,Z1885,Z1885⟩,⟨Z2855,Z7672,Z2855,Z2855⟩,Z3864⟩,⟨⟨(R u14 Z689 14),(R Z6362 u88 88),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R Z2131 u97 97),(R Z7054 u88 88),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R (R Z3096 u44 44) u64 64),(R (R Z5269 u36 36) u100 100)⟩,⟨⟨Z989,(R Z6558 u116 116),Z989,Z989⟩,⟨Z2338,(R (R Z7209 u82 82) u88 88),Z2338,Z2338⟩,Z3454,(R (R Z5786 u36 36) u100 100)⟩⟩,⟨⟨⟨Z179,(R Z6092 u116 116),Z179,Z179⟩,⟨Z1393,(R Z6748 u82 82),Z1393,Z1393⟩,⟨(R u113 Z2634 113),(R Z7504 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3706⟩,⟨⟨(R Z402 u88 88),(R Z6211 u82 82),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1990,Z6900,Z1990,Z1990⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7795 u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z4769⟩,⟨⟨(R u79 Z754 79),(R (R Z6391 u88 88) u116 116),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 Z2164 108),(R (R Z7092 u88 88) u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u63 Z3241 63),Z5436⟩,⟨⟨(R u94 (R u86 Z1110 86) 94),(R Z6590 u116 116),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z7268 u82 82),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3500,Z5853⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5983,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1181,Z6647,Z1181,Z1181⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z7310 u88 88),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,Z3578⟩,⟨⟨(R u65 Z239 65),Z6131,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R Z6794 u88 88),(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64)⟩,⟨(R u113 Z2732 113),(R Z7542 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3767⟩,⟨⟨(R u12 Z463 12),Z6258,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6958 u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u90 Z2995 90),Z7838,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4835⟩,⟨⟨Z951,Z6448,Z951,Z951⟩,⟨(R Z2212 u44 44),(R Z7155 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3317,(R (R Z5610 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6026,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1277,(R Z6702 u116 116),Z1277,Z1277⟩,⟨(R u113 Z2527 113),Z7397,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3633⟩,⟨⟨Z323,Z6156,Z323,Z323⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6845 u116 116),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u63 Z2824 63),(R Z7566 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3829⟩,⟨⟨(R u79 Z556 79),(R Z6295 u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z2105 u33 33),(R Z7035 u116 116),(R Z2105 u33 33),(R Z2105 u33 33)⟩,(R u127 Z3050 127),Z4898⟩,⟨⟨Z976,Z6536,Z976,Z976⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z7185 u82 82) u116 116),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3380,(R (R Z5761 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6066,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1364 u31 31),(R Z6731 u82 82),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u113 Z2572 113),Z7475,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3680⟩,⟨⟨Z372,(R Z6183 u82 82),Z372,Z372⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6881 u116 116),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2872,Z7752,Z2872,Z2872⟩,Z3874⟩,⟨⟨(R (R (R u15 (R Z741 u13 13) 15) u16 16) u31 31),(R Z6368 u88 88),(R (R (R u15 (R Z741 u13 13) 15) u16 16) u31 31),(R (R (R u15 (R Z741 u13 13) 15) u16 16) u31 31)⟩,⟨Z2136,(R Z7068 u88 88),Z2136,Z2136⟩,(R u108 Z3113 108),(R (R Z5277 u38 38) u102 102)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z6563,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2342,(R (R Z7214 u82 82) u88 88),Z2342,Z2342⟩,Z3462,(R (R Z5798 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z6102 u82 82),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u12 Z1404 12),(R Z6756 u82 82),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2656,(R (R Z7509 u88 88) u116 116),Z2656,Z2656⟩,Z3721⟩,⟨⟨Z406,(R Z6220 u82 82),Z406,Z406⟩,⟨Z2006,(R Z6910 u82 82),Z2006,Z2006⟩,⟨(R u49 Z2921 49),Z7802,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4780⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R Z6399 u88 88),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨Z2168,Z7106,Z2168,Z2168⟩,(R u127 Z3250 127),(R (R Z5469 u36 36) u100 100)⟩,⟨⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z6598,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R (R Z2397 u78 78) u126 126),(R Z7274 u82 82),(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,Z3524,(R Z5899 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5959,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1148,Z6615,Z1148,Z1148⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7281 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3545⟩,⟨⟨(R u1 Z206 1),Z6108,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1422 90),(R Z6762 u82 82),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2671 u36 36),(R Z7524 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3739⟩,⟨⟨(R u65 Z437 65),(R Z6227 u82 82),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z2016,Z6931,Z2016,Z2016⟩,⟨(R u113 Z2946 113),Z7814,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4804 u38 38) u102 102)⟩,⟨⟨(R (R (R Z889 u17 17) u22 22) u26 26),Z6416,(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R u108 Z2174 108),Z7138,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u127 Z3256 127),(R (R Z5477 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5996,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1199 32),(R Z6664 u116 116),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u108 Z2498 108),(R Z7319 u88 88),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3595⟩,⟨⟨(R u86 Z276 86),Z6138,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6800 u88 88),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u113 Z2744 113),(R (R Z7549 u88 88) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3793⟩,⟨⟨Z512,Z6278,Z512,Z512⟩,⟨Z2076,Z7012,Z2076,Z2076⟩,⟨(R Z3012 u126 126),Z7851,(R Z3012 u126 126),(R Z3012 u126 126)⟩,(R (R Z4865 u36 36) u100 100)⟩,⟨⟨(R Z964 u81 81),Z6460,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u108 Z2223 108),Z7161,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3324,(R (R Z5621 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6034 u82 82),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z6708 u116 116),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2541,(R Z7405 u88 88),Z2541,Z2541⟩,Z3642⟩,⟨⟨(R u79 Z340 79),Z6163,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1808,Z6861,Z1808,Z1808⟩,⟨(R u127 Z2840 127),Z7617,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3848⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z6334,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z2112,(R Z7045 u82 82),Z2112,Z2112⟩,(R u127 Z3062 127),Z5219⟩,⟨⟨Z982,Z6543,Z982,Z982⟩,⟨(R (R Z2318 u13 13) u61 61),(R Z7200 u82 82),(R (R Z2318 u13 13) u61 61),(R (R Z2318 u13 13) u61 61)⟩,Z3432,(R (R Z5771 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6078,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1376,Z6739,Z1376,Z1376⟩,⟨(R u49 Z2595 49),(R Z7494 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3694⟩,⟨⟨Z386,(R Z6198 u82 82),Z386,Z386⟩,⟨(R (R Z1920 u97 97) u102 102),Z6891,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R Z2884 u64 64),(R Z7766 u116 116),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3880⟩,⟨⟨(R u79 Z746 79),(R Z6378 u88 88),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2145,(R Z7083 u88 88),Z2145,Z2145⟩,(R (R Z3175 u93 93) u126 126),(R (R Z5283 u38 38) u102 102)⟩,⟨⟨Z1023,Z6575,Z1023,Z1023⟩,⟨Z2348,(R (R Z7235 u82 82) u116 116),Z2348,Z2348⟩,Z3488,(R (R Z5812 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5966,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1167,Z6622,Z1167,Z1167⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7289 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3553⟩,⟨⟨(R u65 Z225 65),(R Z6115 u88 88),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6776 u116 116),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2701 49),(R Z7529 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3759⟩,⟨⟨(R u65 Z447 65),Z6242,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z2028,(R Z6949 u88 88),Z2028,Z2028⟩,⟨(R u113 Z2955 113),Z7822,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4810⟩,⟨⟨(R Z938 u17 17),Z6436,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R u108 Z2178 108),Z7145,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3260 127),Z5484⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6008,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1235,Z6672,Z1235,Z1235⟩,⟨(R u49 Z2511 49),Z7379,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3615⟩,⟨⟨(R u15 Z302 15),Z6143,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z6805 u88 88),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7555 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3800⟩,⟨⟨(R u15 Z524 15),(R Z6283 u116 116),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z2080 u102 102),(R Z7024 u116 116),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u63 Z3025 63),(R (R Z4872 u38 38) u102 102)⟩,⟨⟨(R Z969 u81 81),(R Z6482 u116 116),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u108 Z2269 108),Z7169,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3345,(R (R (R (R Z5753 u36 36) u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6042,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z6714 u82 82),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u49 Z2545 49),(R Z7410 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3651⟩,⟨⟨(R u79 Z346 79),Z6168,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6870,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u127 Z2849 127),(R Z7631 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3860⟩,⟨⟨(R u79 Z657 79),Z6346,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2125,(R (R Z7050 u82 82) u116 116),Z2125,Z2125⟩,Z3080,Z5244⟩,⟨⟨Z986,Z6554,Z986,Z986⟩,⟨Z2328,(R (R Z7206 u82 82) u88 88),Z2328,Z2328⟩,Z3439,(R (R Z5780 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z6088,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1389,(R Z6745 u116 116),Z1389,Z1389⟩,⟨(R u49 Z2610 49),(R Z7500 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3701⟩,⟨⟨Z397,(R Z6206 u82 82),Z397,Z397⟩,⟨Z1978,Z6897,Z1978,Z1978⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7791 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3884⟩,⟨⟨(R u79 Z750 79),(R Z6387 u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2155,(R Z7088 u88 88),Z2155,Z2155⟩,(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64),Z5300⟩,⟨⟨(R u86 Z1053 86),Z6586,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u62 Z2360 62),(R Z7255 u82 82),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3495,Z5828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5975 u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1177 u88 88),Z6639,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2454,(R Z7293 u88 88),Z2454,Z2454⟩,Z3561⟩,⟨⟨(R u65 Z233 65),Z6120,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6790 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2719 49),(R (R Z7536 u88 88) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3763⟩,⟨⟨Z455,Z6254,Z455,Z455⟩,⟨Z2039,(R Z6955 u88 88),Z2039,Z2039⟩,⟨Z2965,(R Z7831 u116 116),Z2965,Z2965⟩,Z4831⟩,⟨⟨Z948,Z6442,Z948,Z948⟩,⟨Z2187,Z7151,Z2187,Z2187⟩,(R u127 Z3296 127),Z5504⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6019 u116 116),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1264 90),Z6695,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z7394,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3619⟩,⟨⟨(R u15 Z317 15),Z6148,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1765,(R Z6826 u116 116),Z1765,Z1765⟩,⟨Z2806,(R Z7563 u88 88),Z2806,Z2806⟩,Z3820⟩,⟨⟨(R u79 Z550 79),Z6291,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2084,Z7032,Z2084,Z2084⟩,(R u63 Z3037 63),Z4883⟩,⟨⟨Z973,Z6491,Z973,Z973⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z7174 u82 82) u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3372,(R (R (R (R Z5757 u36 36) u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨Z113,Z6054,Z113,Z113⟩,⟨Z1341,(R Z6728 u116 116),Z1341,Z1341⟩,⟨(R u49 Z2549 49),Z7459,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3666⟩,⟨⟨Z365,(R (R Z6178 u82 82) u88 88),Z365,Z365⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6878 u116 116),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2859,(R Z7682 u116 116),Z2859,Z2859⟩,Z3866⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z6363 u88 88),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R Z2133 u97 97),Z7064,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u108 Z3100 108),(R (R Z5270 u36 36) u100 100)⟩,⟨⟨Z990,(R Z6559 u116 116),Z990,Z990⟩,⟨Z2339,(R (R Z7211 u82 82) u88 88),Z2339,Z2339⟩,Z3456,(R (R Z5791 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z6094,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1394,(R (R Z6750 u82 82) u88 88),Z1394,Z1394⟩,⟨(R u113 Z2635 113),(R Z7505 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3716⟩,⟨⟨(R Z403 u88 88),(R Z6212 u82 82),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z2001,(R (R Z6903 u82 82) u88 88),Z2001,Z2001⟩,⟨(R (R Z2911 u88 88) u116 116),Z7796,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,(R (R Z4774 u36 36) u100 100)⟩,⟨⟨(R u79 Z755 79),(R Z6394 u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 Z2165 108),(R Z7093 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R (R u63 (R (R Z3247 u31 31) u61 61) 63) u64 64),Z5439⟩,⟨⟨(R u94 (R u86 Z1111 86) 94),(R Z6591 u116 116),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2375,(R (R Z7269 u82 82) u116 116),Z2375,Z2375⟩,Z3501,Z5869⟩⟩⟩,⟨⟨⟨⟨Z35,Z5990,Z35,Z35⟩,⟨(R u32 Z1187 32),Z6659,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u108 Z2491 108),(R Z7311 u88 88),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3579⟩,⟨⟨Z244,Z6132,Z244,Z244⟩,⟨(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R Z6796 u88 88),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64)⟩,⟨(R u113 Z2733 113),(R (R Z7543 u88 88) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3769⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z6260,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6970,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u90 Z3001 90),Z7839,(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z4836⟩,⟨⟨Z952,Z6454,Z952,Z952⟩,⟨(R Z2214 u44 44),Z7156,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3318,(R (R Z5614 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6027,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1287 u81 81) u93 93),(R Z6703 u116 116),(R (R Z1287 u81 81) u93 93),(R (R Z1287 u81 81) u93 93)⟩,⟨(R u113 Z2530 113),(R Z7398 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3635⟩,⟨⟨(R u79 Z328 79),(R Z6158 u116 116),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6852,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u63 Z2826 63),Z7577,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3830⟩,⟨⟨(R u79 Z557 79),Z6298,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z2107 u33 33),Z7036,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u127 Z3051 127),Z4901⟩,⟨⟨Z977,Z6538,Z977,Z977⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z7186 u82 82),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3382,(R (R Z5766 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6067,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1366 u31 31),Z6733,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2573 113),Z7484,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3684⟩,⟨⟨(R Z377 u16 16),(R Z6186 u82 82),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1897 u33 33),(R Z6882 u116 116),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2875,Z7755,Z2875,Z2875⟩,Z3875⟩,⟨⟨(R u79 Z742 79),(R Z6370 u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2141,Z7072,Z2141,Z2141⟩,(R u108 Z3116 108),(R (R Z5278 u38 38) u102 102)⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z6566,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2343,(R Z7225 u82 82),Z2343,Z2343⟩,Z3463,(R (R Z5800 u38 38) u102 102)⟩⟩,⟨⟨⟨Z194,(R Z6103 u82 82),Z194,Z194⟩,⟨(R u32 (R u12 Z1411 12) 32),(R Z6757 u82 82),(R u32 (R u12 Z1411 12) 32),(R u32 (R u12 Z1411 12) 32)⟩,⟨Z2665,(R Z7510 u88 88),Z2665,Z2665⟩,Z3722⟩,⟨⟨(R u1 Z414 1),(R (R Z6222 u82 82) u116 116),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z2007,(R Z6911 u82 82),Z2007,Z2007⟩,⟨(R u49 Z2927 49),Z7804,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z4781⟩,⟨⟨(R (R (R Z885 u17 17) u22 22) u26 26),Z6402,(R (R (R Z885 u17 17) u22 22) u26 26),(R (R (R Z885 u17 17) u22 22) u26 26)⟩,⟨Z2169,Z7131,Z2169,Z2169⟩,(R u127 Z3251 127),(R (R Z5470 u36 36) u100 100)⟩,⟨⟨Z1129,Z6599,Z1129,Z1129⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R Z7275 u82 82) u116 116),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,Z3525,Z5915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5960,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1153 u31 31),Z6616,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7282 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3546⟩,⟨⟨(R u1 Z207 1),Z6110,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1424 90),(R Z6765 u88 88),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2672 u36 36),(R Z7525 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3741⟩,⟨⟨(R u65 Z440 65),(R Z6230 u82 82),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z2024,(R Z6932 u88 88),Z2024,Z2024⟩,⟨(R u113 Z2947 113),(R Z7816 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4806⟩,⟨⟨Z917,Z6423,Z917,Z917⟩,⟨(R u108 Z2175 108),Z7141,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u127 Z3257 127),(R (R Z5479 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5998,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1200 32),Z6666,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2504,Z7331,Z2504,Z2504⟩,Z3596⟩,⟨⟨(R u86 Z285 86),Z6139,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6802 u88 88),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2745 113),(R Z7551 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3794⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z6279,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R (R Z2077 u100 100) u102 102),Z7016,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z3018,(R Z7852 u116 116),Z3018,Z3018⟩,(R (R Z4866 u36 36) u100 100)⟩,⟨⟨(R Z965 u81 81),Z6467,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u108 Z2224 108),Z7162,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3325,(R (R Z5623 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6035 u82 82),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z6710,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u49 Z2542 49),(R Z7407 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3644⟩,⟨⟨(R u79 Z341 79),Z6164,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1809,Z6865,Z1809,Z1809⟩,⟨(R u127 Z2841 127),Z7622,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3849⟩,⟨⟨(R (R u12 Z589 12) u44 44),Z6336,(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨Z2113,(R Z7046 u82 82),Z2113,Z2113⟩,(R u127 Z3063 127),(R (R Z5237 u36 36) u100 100)⟩,⟨⟨Z983,Z6546,Z983,Z983⟩,⟨(R (R Z2319 u13 13) u61 61),(R (R Z7202 u82 82) u88 88),(R (R Z2319 u13 13) u61 61),(R (R Z2319 u13 13) u61 61)⟩,Z3433,(R (R Z5772 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6079,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1381,Z6740,Z1381,Z1381⟩,⟨(R u49 Z2596 49),(R Z7495 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3696⟩,⟨⟨Z390,(R Z6199 u82 82),Z390,Z390⟩,⟨(R (R Z1922 u97 97) u102 102),Z6892,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2888,(R Z7767 u116 116),Z2888,Z2888⟩,Z3881⟩,⟨⟨(R u79 Z747 79),(R Z6379 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2146,(R Z7085 u88 88),Z2146,Z2146⟩,(R u62 Z3194 62),Z5285⟩,⟨⟨(R u29 Z1037 29),Z6576,(R u29 Z1037 29),(R u29 Z1037 29)⟩,⟨(R u14 Z2352 14),(R Z7251 u82 82),(R u14 Z2352 14),(R u14 Z2352 14)⟩,Z3489,(R (R Z5814 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5968,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1168,Z6623,Z1168,Z1168⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7290 u82 82) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3555⟩,⟨⟨(R u65 Z226 65),(R Z6116 u88 88),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R u29 (R Z1468 u13 13) 29) u30 30) u31 31),Z6777,(R (R (R u29 (R Z1468 u13 13) 29) u30 30) u31 31),(R (R (R u29 (R Z1468 u13 13) 29) u30 30) u31 31)⟩,⟨(R u49 Z2706 49),(R Z7530 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3760⟩,⟨⟨(R u65 Z449 65),Z6244,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z2029,(R Z6951 u88 88),Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R Z7827 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4811⟩,⟨⟨(R Z939 u17 17),(R Z6438 u116 116),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2179,Z7146,Z2179,Z2179⟩,(R u127 Z3261 127),Z5490⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6015,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1248 29),(R Z6690 u116 116),(R u29 Z1248 29),(R u29 Z1248 29)⟩,⟨(R u49 Z2514 49),Z7384,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3616⟩,⟨⟨(R u15 Z308 15),Z6144,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6817,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u86 Z2783 86),(R Z7556 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3810⟩,⟨⟨(R u15 Z525 15),Z6286,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z2081 u100 100),Z7025,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u63 Z3031 63),(R (R Z4873 u38 38) u102 102)⟩,⟨⟨Z970,(R Z6483 u116 116),Z970,Z970⟩,⟨(R u108 Z2271 108),(R Z7170 u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3352,(R (R (R (R Z5754 u36 36) u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6046 u88 88),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u90 Z1330 90),(R Z6717 u88 88),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u49 Z2546 49),Z7422,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3661⟩,⟨⟨Z349,(R Z6170 u82 82),Z349,Z349⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6871 u116 116),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u127 Z2850 127),Z7632,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3861⟩,⟨⟨(R u79 Z659 79),(R Z6350 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2128,(R Z7051 u82 82),Z2128,Z2128⟩,Z3086,Z5245⟩,⟨⟨Z987,Z6555,Z987,Z987⟩,⟨Z2329,(R (R Z7207 u82 82) u88 88),Z2329,Z2329⟩,Z3451,(R (R Z5781 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z6090 u116 116),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1390,Z6746,Z1390,Z1390⟩,⟨(R u113 Z2632 113),(R Z7502 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3703⟩,⟨⟨(R Z400 u88 88),(R Z6207 u82 82),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1981,(R Z6898 u116 116),Z1981,Z1981⟩,⟨(R (R Z2908 u88 88) u116 116),Z7792,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z3885⟩,⟨⟨(R u79 Z751 79),(R Z6388 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2156,(R Z7089 u88 88),Z2156,Z2156⟩,(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64),Z5307⟩,⟨⟨(R u86 Z1059 86),Z6587,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u14 Z2361 14),(R Z7256 u82 82),(R u14 Z2361 14),(R u14 Z2361 14)⟩,Z3496,Z5847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5978,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1179 u88 88),Z6640,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2476 u16 16) u44 44),(R Z7307 u88 88),(R (R Z2476 u16 16) u44 44),(R (R Z2476 u16 16) u44 44)⟩,Z3572⟩,⟨⟨(R u65 Z237 65),Z6122,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6791,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2727 113),(R Z7537 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3764⟩,⟨⟨Z459,Z6255,Z459,Z459⟩,⟨Z2040,(R (R Z6956 u88 88) u116 116),Z2040,Z2040⟩,⟨(R u62 Z2977 62),Z7832,(R u62 Z2977 62),(R u62 Z2977 62)⟩,Z4832⟩,⟨⟨Z949,Z6446,Z949,Z949⟩,⟨Z2189,Z7152,Z2189,Z2189⟩,(R u127 Z3298 127),Z5506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6022,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1265 90),Z6696,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2525 113),(R Z7395 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3620⟩,⟨⟨(R u15 Z318 15),Z6154,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1783,Z6841,Z1783,Z1783⟩,⟨(R u63 Z2814 63),(R (R Z7564 u88 88) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3823⟩,⟨⟨(R u79 Z551 79),Z6292,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2090,Z7033,Z2090,Z2090⟩,(R u127 Z3045 127),Z4885⟩,⟨⟨Z974,Z6534,Z974,Z974⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z7176 u82 82),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3375,(R (R (R (R Z5758 u36 36) u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6062,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1343,Z6729,Z1343,Z1343⟩,⟨(R u49 Z2550 49),Z7467,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3668⟩,⟨⟨Z366,(R (R Z6179 u82 82) u88 88),Z366,Z366⟩,⟨(R (R Z1893 u33 33) u38 38),Z6879,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2860,Z7750,Z2860,Z2860⟩,Z3868⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R Z6364 u88 88),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R Z2134 u97 97),Z7066,(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u108 Z3107 108),(R (R Z5273 u36 36) u100 100)⟩,⟨⟨Z1004,(R Z6560 u116 116),Z1004,Z1004⟩,⟨Z2340,(R (R (R Z7212 u82 82) u88 88) u116 116),Z2340,Z2340⟩,Z3458,(R (R Z5792 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z6095,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u32 Z1399 32),(R Z6752 u82 82),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2636 113),(R Z7506 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3718⟩,⟨⟨(R Z404 u88 88),(R Z6218 u82 82),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z2002,(R Z6905 u82 82),Z2002,Z2002⟩,⟨Z2912,Z7797,Z2912,Z2912⟩,(R (R Z4775 u38 38) u102 102)⟩,⟨⟨(R u79 Z757 79),(R Z6395 u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 Z2166 108),(R Z7094 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u127 Z3248 127),Z5440⟩,⟨⟨(R u86 Z1112 86),Z6594,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z7270 u82 82),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,Z3517,Z5879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5991,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1190 32),Z6660,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u108 Z2492 108),(R Z7313 u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3589⟩,⟨⟨Z247,Z6134,Z247,Z247⟩,⟨Z1712,(R Z6797 u88 88),Z1712,Z1712⟩,⟨(R u113 Z2738 113),(R Z7545 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3771⟩,⟨⟨(R u90 Z495 90),Z6264,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z2064,Z6994,Z2064,Z2064⟩,⟨(R u90 Z3006 90),(R Z7841 u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩,(R (R (R (R Z4859 u36 36) u38 38) u100 100) u102 102)⟩,⟨⟨Z960,Z6455,Z960,Z960⟩,⟨(R u108 Z2217 108),Z7157,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3319,(R (R Z5615 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z6030,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z6704 u116 116),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u113 Z2531 113),(R Z7399 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3637⟩,⟨⟨(R u79 Z331 79),(R Z6159 u116 116),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6854,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2829,Z7596,Z2829,Z2829⟩,Z3832⟩,⟨⟨(R Z562 u76 76),Z6302,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z2108 u33 33),(R (R Z7039 u82 82) u88 88),(R Z2108 u33 33),(R Z2108 u33 33)⟩,(R u127 Z3056 127),Z5209⟩,⟨⟨Z979,Z6539,Z979,Z979⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z7188 u82 82) u88 88),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3392,(R (R Z5768 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6068,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1369,(R Z6734 u88 88),Z1369,Z1369⟩,⟨(R u113 Z2575 113),(R Z7487 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3686⟩,⟨⟨(R Z378 u16 16),(R Z6194 u82 82),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1912,Z6883,Z1912,Z1912⟩,⟨Z2878,Z7758,Z2878,Z2878⟩,Z3876⟩,⟨⟨(R u79 Z743 79),(R Z6371 u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2142,Z7078,Z2142,Z2142⟩,(R Z3119 u116 116),(R (R Z5279 u38 38) u102 102)⟩,⟨⟨(R (R Z1020 u82 82) u116 116),Z6567,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2344,(R Z7226 u82 82),Z2344,Z2344⟩,Z3464,(R (R Z5807 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6104 u82 82),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1412 32),(R Z6758 u82 82),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2668 u36 36),(R Z7511 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3724⟩,⟨⟨(R u1 Z415 1),(R (R Z6223 u82 82) u116 116),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z2009,(R Z6913 u82 82),Z2009,Z2009⟩,⟨(R u49 Z2932 49),Z7807,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4782⟩,⟨⟨(R (R (R Z886 u17 17) u22 22) u26 26),Z6410,(R (R (R Z886 u17 17) u22 22) u26 26),(R (R (R Z886 u17 17) u22 22) u26 26)⟩,⟨Z2170,Z7133,Z2170,Z2170⟩,(R u127 Z3252 127),(R (R Z5471 u36 36) u100 100)⟩,⟨⟨Z1130,Z6600,Z1130,Z1130⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R Z7276 u82 82),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,Z3536,(R Z5943 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25414 ok25414)
